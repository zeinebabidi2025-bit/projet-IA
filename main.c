/*
 * OUTSPELL - Jeu de lettres, humain contre IA
 * Projet : Fondements de l'IA
 *
 * Regles :
 *  - Chaque joueur ajoute une lettre a son tour.
 *  - Il doit toujours exister un mot qui commence par les lettres posees.
 *  - Celui qui termine un mot IMPOSSIBLE A PROLONGER gagne.
 *  - Celui qui ne joue pas avant 30 secondes perd.
 *  - Une lettre qui ne mene a aucun mot est bloquee : il faut en
 *    choisir une autre.
 *  - DEFI (comme dans le jeu Ghost) : a son tour, au lieu de jouer, on
 *    peut demander a l'adversaire le mot qu'il a en tete.
 *    S'il a un mot, celui qui a demande perd. Sinon, il gagne.
 *
 * L'IA utilise l'algorithme MINIMAX sur un trie (arbre de lettres).
 * L'interface utilise l'API Windows (GDI) : aucune bibliotheque a installer.
 * Les fichiers fr.txt et en.txt doivent etre dans le dossier du projet.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <windows.h>

#define NB_LETTRES   26
#define TAILLE_MOT   64
#define TEMPS_MAX    30      /* secondes par tour */
#define DELAI_IA     1000    /* pause avant le coup de l'IA (ms) */
#define SCORE_GAGNE  100
#define PROF_MOYEN   3       /* coups d'avance au niveau moyen */
#define MOTS_RARES   5       /* l'IA defie s'il reste peu de mots possibles */
#define LG_MAX       25      /* longueur maximale d'une reponse */
#define PROF_TOTALE  1000    /* niveau difficile : jusqu'aux feuilles */

#define LARGEUR      960     /* taille de la fenetre */
#define HAUTEUR      640
#define ECHELLE      2       /* on dessine 2x plus grand puis on reduit : */
                             /* les bords sont ainsi bien lisses          */
#define ANGLE        (-0.07) /* inclinaison du plateau (radians) */
#define CASE         72      /* taille d'une case du plateau */

/* Couleurs */
#define NOIR         RGB(20, 18, 15)
#define BLANC        RGB(255, 255, 255)
#define ROUGE        RGB(190, 40, 30)
#define VERT_CLAIR   RGB(150, 235, 130)
#define JAUNE        RGB(255, 215, 90)

enum { HUMAIN, IA };
enum { FACILE, MOYEN, DIFFICILE };
enum { FRANCAIS, ANGLAIS };
enum { ECRAN_MENU, ECRAN_REGLES, ECRAN_JEU, ECRAN_DEFI, ECRAN_FIN };
enum {
    FIN_MOT, FIN_TEMPS, FIN_ABANDON,
    FIN_IA_SAIT,             /* defi : l'IA avait un mot */
    FIN_IA_BLUFF,            /* defi : l'IA n'avait pas de mot */
    FIN_REPONSE_OK,          /* defi : l'humain a donne un mot */
    FIN_REPONSE_RATEE        /* defi : l'humain n'a pas trouve */
};

/* Aspect d'une piece en bois */
enum { BOIS_NORMAL, BOIS_CHOISI, BOIS_SOMBRE, BOIS_ROUGE };

/* Actions des boutons. ACTION_LETTRE + 0..25 = lettres du clavier */
enum {
    ACTION_AUCUNE, ACTION_JOUER, ACTION_MENU, ACTION_REGLES,
    ACTION_QUITTER, ACTION_ABANDON,
    ACTION_DEFIER, ACTION_VALIDER, ACTION_EFFACER,
    ACTION_NIVEAU  = 10,     /* + FACILE, MOYEN, DIFFICILE */
    ACTION_LANGUE  = 20,     /* + FRANCAIS, ANGLAIS */
    ACTION_PREMIER = 30,     /* + HUMAIN, IA */
    ACTION_LETTRE  = 100
};

/* ------------------------------------------------------------------ */
/* 1. STRUCTURES ET VARIABLES                                         */
/* ------------------------------------------------------------------ */

/* Un noeud du trie : chaque fils correspond a une lettre (0 = 'a') */
typedef struct Noeud {
    struct Noeud *fils[NB_LETTRES];
    int finMot;              /* 1 si un mot se termine ici */
} Noeud;

typedef struct {
    int niveau, langue, premier;
} Options;

typedef struct {
    int humain, ia;
} Scores;

typedef struct {
    char mot[TAILLE_MOT];    /* lettres deja posees */
    int lg;
    const Noeud *n;          /* position actuelle dans le trie */
    int tour;
    DWORD debutTour;         /* heure de debut du tour (ms) */
    int refusee[NB_LETTRES]; /* lettres refusees pendant ce tour */
    int derniereRefusee;     /* -1 si aucune */
    int gagnant, raison;
    char exemple[TAILLE_MOT];
    char reponse[TAILLE_MOT]; /* mot tape pendant un defi */
    int lgReponse;
    int reponseFausse;        /* 1 : mot inconnu, 2 : mot trop court */
} Partie;

typedef struct {
    int x, y, l, h, action;
} Bouton;

static Options options = { MOYEN, FRANCAIS, HUMAIN };
static Scores  scores  = { 0, 0 };   /* remis a zero a chaque lancement */
static Partie  partie;
static Noeud  *racine = NULL;
static int     ecran = ECRAN_MENU;

static HWND    fenetre;
static HDC     dcFond, dcImage;      /* plateau vide / image complete */
static Bouton  boutons[64];          /* boutons visibles a l'ecran */
static int     nbBoutons = 0;
static int     survol = ACTION_AUCUNE;
static int     dernierReste = -1;

/* ------------------------------------------------------------------ */
/* 2. DICTIONNAIRE (TRIE)                                             */
/* ------------------------------------------------------------------ */

Noeud *creerNoeud(void)
{
    Noeud *n = (Noeud *)calloc(1, sizeof(Noeud));
    if (n == NULL) {
        printf("Erreur : memoire insuffisante.\n");
        exit(1);
    }
    return n;
}

void libererTrie(Noeud *n)
{
    int i;
    if (n == NULL) return;
    for (i = 0; i < NB_LETTRES; i++)
        libererTrie(n->fils[i]);
    free(n);
}

/* Ajoute un mot en creant les noeuds manquants */
void insererMot(Noeud *racine, const char *mot)
{
    int i, c;
    Noeud *n = racine;

    for (i = 0; mot[i] != '\0'; i++)
        if (mot[i] < 'a' || mot[i] > 'z') return;   /* mot ignore */
    if (i == 0) return;

    for (i = 0; mot[i] != '\0'; i++) {
        c = mot[i] - 'a';
        if (n->fils[c] == NULL)
            n->fils[c] = creerNoeud();
        n = n->fils[c];
    }
    n->finMot = 1;
}

/* Charge un fichier (un mot par ligne). Renvoie NULL s'il est absent. */
Noeud *chargerDictionnaire(int langue)
{
    const char *nom = (langue == FRANCAIS) ? "fr.txt" : "en.txt";
    char chemin[64], mot[TAILLE_MOT];
    Noeud *racine;
    FILE *f = fopen(nom, "r");

    if (f == NULL) {         /* .exe lance depuis bin\Debug */
        sprintf(chemin, "..\\..\\%s", nom);
        f = fopen(chemin, "r");
    }
    if (f == NULL) return NULL;

    racine = creerNoeud();
    while (fscanf(f, "%63s", mot) == 1)
        insererMot(racine, mot);
    fclose(f);
    return racine;
}

/* Une feuille = un mot qu'on ne peut plus prolonger = fin de partie */
int estFeuille(const Noeud *n)
{
    int i;
    for (i = 0; i < NB_LETTRES; i++)
        if (n->fils[i] != NULL) return 0;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 3. INTELLIGENCE ARTIFICIELLE                                       */
/* ------------------------------------------------------------------ */

/*
 * MINIMAX : l'IA est MAX, l'humain est MIN.
 *  n          : position actuelle (noeud du trie)
 *  profondeur : nombre de coups simules depuis la vraie position
 *  profMax    : limite de profondeur (selon le niveau)
 *  tour       : joueur qui doit jouer maintenant
 *
 * On retire la profondeur du score pour que l'IA gagne le plus vite
 * possible, ou perde le plus tard possible.
 */
int minimax(const Noeud *n, int profondeur, int profMax, int tour)
{
    int i, score, meilleur;

    /* Fin de partie : le gagnant est celui qui VIENT de jouer */
    if (estFeuille(n)) {
        if (tour == HUMAIN) return SCORE_GAGNE - profondeur;
        return profondeur - SCORE_GAGNE;
    }

    /* Limite atteinte : on ne sait pas qui gagne */
    if (profondeur >= profMax) return 0;

    meilleur = (tour == IA) ? -1000 : 1000;
    for (i = 0; i < NB_LETTRES; i++) {
        if (n->fils[i] == NULL) continue;
        if (tour == IA) {                       /* MAX */
            score = minimax(n->fils[i], profondeur + 1, profMax, HUMAIN);
            if (score > meilleur) meilleur = score;
        } else {                                /* MIN */
            score = minimax(n->fils[i], profondeur + 1, profMax, IA);
            if (score < meilleur) meilleur = score;
        }
    }
    return meilleur;
}

/* Choisit la lettre de l'IA (0 a 25) */
int choisirLettreIA(const Noeud *n, int niveau)
{
    int candidats[NB_LETTRES];
    int nb = 0, i, score, meilleur = -1000;
    int profMax = (niveau == MOYEN) ? PROF_MOYEN : PROF_TOTALE;

    for (i = 0; i < NB_LETTRES; i++) {
        if (n->fils[i] == NULL) continue;

        if (niveau == FACILE)
            score = 0;       /* toutes les lettres se valent : hasard */
        else
            score = minimax(n->fils[i], 1, profMax, HUMAIN);

        if (score > meilleur) {
            meilleur = score;
            nb = 0;
        }
        if (score == meilleur)
            candidats[nb++] = i;
    }
    /* Hasard entre les meilleurs coups, pour varier les parties */
    return candidats[rand() % nb];
}

/*
 * Vocabulaire de l'IA : elle connait 50 % des mots en facile, 80 % en
 * moyen et 100 % en difficile. Le calcul depend seulement des lettres,
 * donc un mot connu le reste pendant tout le jeu.
 */
int motConnu(const char *mot, int niveau)
{
    unsigned h = 5381;
    int limite = (niveau == FACILE) ? 50 : (niveau == MOYEN) ? 80 : 100;

    while (*mot != '\0') h = h * 33 + (unsigned char)*mot++;
    return (int)((h >> 8) % 100) < limite;
}

/*
 * Cherche (en profondeur) un mot connu PLUS LONG que les lettres posees.
 * "mot" contient deja lg lettres ; il est complete si on trouve.
 */
int chercherMot(const Noeud *n, char *mot, int lg, int niveau)
{
    int k, i, debut = rand() % NB_LETTRES;

    for (k = 0; k < NB_LETTRES; k++) {
        i = (debut + k) % NB_LETTRES;
        if (n->fils[i] == NULL) continue;
        mot[lg] = (char)('a' + i);
        mot[lg + 1] = '\0';
        if (n->fils[i]->finMot && motConnu(mot, niveau)) return 1;
        if (chercherMot(n->fils[i], mot, lg + 1, niveau)) return 1;
    }
    mot[lg] = '\0';
    return 0;
}

/* Nombre de mots encore possibles a partir d'une position */
int compterMots(const Noeud *n)
{
    int i, total = 0;
    for (i = 0; i < NB_LETTRES; i++)
        if (n->fils[i] != NULL)
            total += n->fils[i]->finMot + compterMots(n->fils[i]);
    return total;
}

/*
 * L'IA doit-elle demander son mot a l'humain ?
 * Seulement si les mots possibles sont rares (l'humain bluffe peut-etre).
 * Facile : une fois sur huit. Sinon : si Minimax prevoit une defaite.
 */
int iaVeutDefier(const Noeud *n, int lg, int niveau)
{
    int profMax = (niveau == MOYEN) ? PROF_MOYEN : PROF_TOTALE;

    if (lg < 3) return 0;
    if (niveau == FACILE)
        return compterMots(n) <= MOTS_RARES && rand() % 8 == 0;
    return minimax(n, 0, profMax, IA) < 0
           && compterMots(n) <= MOTS_RARES
           && rand() % 2 == 0;
}

/* ------------------------------------------------------------------ */
/* 4. OUTILS DE DESSIN                                                */
/* ------------------------------------------------------------------ */

/* Choisit le texte selon la langue du jeu */
const wchar_t *tr(const wchar_t *fr, const wchar_t *en)
{
    return (options.langue == FRANCAIS) ? fr : en;
}

/* Place le repere de dessin : rotation autour de (cx, cy) + echelle */
void repere(HDC dc, double angle, double cx, double cy)
{
    XFORM t;
    double c = cos(angle), s = sin(angle);
    t.eM11 = (FLOAT)(ECHELLE * c);
    t.eM12 = (FLOAT)(ECHELLE * s);
    t.eM21 = (FLOAT)(-ECHELLE * s);
    t.eM22 = (FLOAT)(ECHELLE * c);
    t.eDx  = (FLOAT)(ECHELLE * (cx - c * cx + s * cy));
    t.eDy  = (FLOAT)(ECHELLE * (cy - s * cx - c * cy));
    SetGraphicsMode(dc, GM_ADVANCED);
    SetWorldTransform(dc, &t);
}

/* Ecrit un texte centre sur (x, y). contour > 0 : bord blanc epais */
void texte(HDC dc, const wchar_t *t, int x, int y, int taille,
           COLORREF coul, int contour)
{
    HFONT f = CreateFontW(-taille, 0, 0, 0, FW_BOLD, 0, 0, 0,
                          DEFAULT_CHARSET, OUT_TT_PRECIS, CLIP_DEFAULT_PRECIS,
                          ANTIALIASED_QUALITY, VARIABLE_PITCH | FF_SWISS,
                          L"Arial");
    HGDIOBJ ancienne = SelectObject(dc, f);
    SIZE s;
    int lg = lstrlenW(t);

    SetBkMode(dc, TRANSPARENT);
    SetTextAlign(dc, TA_LEFT | TA_TOP);
    GetTextExtentPoint32W(dc, t, lg, &s);
    x -= s.cx / 2;
    y -= s.cy / 2;

    if (contour > 0) {
        LOGBRUSH b = { BS_SOLID, BLANC, 0 };
        HPEN p = ExtCreatePen(PS_GEOMETRIC | PS_SOLID | PS_JOIN_ROUND,
                              contour * 2, &b, 0, NULL);
        HGDIOBJ ancien = SelectObject(dc, p);
        BeginPath(dc);
        TextOutW(dc, x, y, t, lg);
        EndPath(dc);
        StrokePath(dc);
        SelectObject(dc, ancien);
        DeleteObject(p);
    }
    SetTextColor(dc, coul);
    TextOutW(dc, x, y, t, lg);
    SelectObject(dc, ancienne);
    DeleteObject(f);
}

void rectangleRond(HDC dc, int x, int y, int l, int h, int r, COLORREF c)
{
    HBRUSH b = CreateSolidBrush(c);
    HGDIOBJ ab = SelectObject(dc, b);
    HGDIOBJ ap = SelectObject(dc, GetStockObject(NULL_PEN));
    RoundRect(dc, x, y, x + l + 1, y + h + 1, r, r);
    SelectObject(dc, ab);
    SelectObject(dc, ap);
    DeleteObject(b);
}

/* Texte clair sur une plaque sombre, lisible malgre le quadrillage */
void etiquette(HDC dc, const wchar_t *t, int x, int y, int taille, COLORREF coul)
{
    HFONT f = CreateFontW(-taille, 0, 0, 0, FW_BOLD, 0, 0, 0,
                          DEFAULT_CHARSET, OUT_TT_PRECIS, CLIP_DEFAULT_PRECIS,
                          ANTIALIASED_QUALITY, VARIABLE_PITCH | FF_SWISS,
                          L"Arial");
    HGDIOBJ ancienne = SelectObject(dc, f);
    SIZE s;

    GetTextExtentPoint32W(dc, t, lstrlenW(t), &s);
    SelectObject(dc, ancienne);
    DeleteObject(f);
    rectangleRond(dc, x - s.cx / 2 - 14, y - taille * 7 / 10,
                  s.cx + 28, taille * 14 / 10, 14, RGB(16, 66, 28));
    texte(dc, t, x, y, taille, coul, 0);
}

/* Dessine une piece en bois : ombre, tranche, puis veines du bois */
void pieceBois(HDC dc, int x, int y, int l, int h, int style)
{
    int i, v, r = 226, g = 196, b = 156;
    int rayon = (h < 40) ? 8 : 12;

    if (style == BOIS_CHOISI) { r = 255; g = 208; b = 92; }
    if (style == BOIS_SOMBRE) { r = 128; g = 140; b = 104; }
    if (style == BOIS_ROUGE)  { r = 214; g = 112; b = 92; }

    rectangleRond(dc, x + 3, y + 5, l, h, rayon, RGB(12, 50, 20));
    rectangleRond(dc, x, y + 3, l, h, rayon, RGB(r * 6 / 10, g * 5 / 10, b * 4 / 10));
    rectangleRond(dc, x, y, l, h, rayon, RGB(r, g, b));

    /* Veines : lignes horizontales un peu plus claires ou foncees */
    SaveDC(dc);
    BeginPath(dc);
    RoundRect(dc, x, y, x + l + 1, y + h + 1, rayon, rayon);
    EndPath(dc);
    SelectClipPath(dc, RGN_AND);
    for (i = 0; i < h; i++) {
        HPEN p;
        HGDIOBJ ancien;
        v = (int)(7 * sin(i * 0.9 + x) + 6 * sin(i * 2.3 + y))
            + 12 - 20 * i / h;
        p = CreatePen(PS_SOLID, 1, RGB(min(255, r + v), min(255, g + v),
                                       min(255, b + v)));
        ancien = SelectObject(dc, p);
        MoveToEx(dc, x, y + i, NULL);
        LineTo(dc, x + l + 1, y + i);
        SelectObject(dc, ancien);
        DeleteObject(p);
    }
    RestoreDC(dc, -1);
}

/* Une lettre en bois */
void pieceLettre(HDC dc, char c, int x, int y, int cote, int style)
{
    wchar_t t[2] = { 0, 0 };
    pieceBois(dc, x, y, cote, cote, style);
    if (c >= 'a' && c <= 'z') c = (char)(c - 'a' + 'A');
    t[0] = (wchar_t)c;
    if (c != ' ')
        texte(dc, t, x + cote / 2, y + cote / 2, cote * 62 / 100, NOIR, 0);
}

/* Dessine un bouton et le memorise pour detecter les clics */
void bouton(HDC dc, const wchar_t *t, int x, int y, int l, int h,
            int taille, int action, int choisi)
{
    Bouton *b = &boutons[nbBoutons++];
    b->x = x; b->y = y; b->l = l; b->h = h; b->action = action;

    if (survol == action) y -= 2;    /* le bouton se souleve */
    pieceBois(dc, x, y, l, h, choisi ? BOIS_CHOISI : BOIS_NORMAL);
    texte(dc, t, x + l / 2, y + h / 2, taille, NOIR, 0);
}

/* Cree une image en memoire et renvoie son contexte de dessin */
HDC creerImage(int l, int h, DWORD **pixels)
{
    BITMAPINFO bi;
    void *p = NULL;
    HDC dc = CreateCompatibleDC(NULL);
    HBITMAP bmp;

    ZeroMemory(&bi, sizeof bi);
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bi.bmiHeader.biWidth = l;
    bi.bmiHeader.biHeight = -h;
    bi.bmiHeader.biPlanes = 1;
    bi.bmiHeader.biBitCount = 32;
    bmp = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, &p, NULL, 0);
    if (bmp == NULL) exit(1);
    SelectObject(dc, bmp);
    if (pixels != NULL) *pixels = (DWORD *)p;
    return dc;
}

/* Le plateau vert, dessine une seule fois au lancement */
void creerFond(void)
{
    DWORD *px;
    int x, y, i, L = LARGEUR * ECHELLE, H = HAUTEUR * ECHELLE;
    HPEN p;

    dcFond = creerImage(L, H, &px);
    dcImage = creerImage(L, H, NULL);

    /* Vert plus clair au centre, plus sombre dans les coins */
    for (y = 0; y < H; y++)
        for (x = 0; x < L; x++) {
            double dx = (x - L / 2.0) / L, dy = (y - H / 2.0) / H;
            double k = 1.0 - 0.75 * (dx * dx + dy * dy);
            px[y * L + x] = ((DWORD)(30 * k) << 16) | ((DWORD)(104 * k) << 8)
                            | (DWORD)(44 * k);
        }

    /* Quadrillage incline */
    repere(dcFond, ANGLE, LARGEUR / 2, HAUTEUR / 2);
    p = CreatePen(PS_SOLID, 3, RGB(112, 156, 118));
    SelectObject(dcFond, p);
    for (i = -10; i <= 10; i++) {
        MoveToEx(dcFond, LARGEUR / 2 + i * CASE, -200, NULL);
        LineTo(dcFond, LARGEUR / 2 + i * CASE, HAUTEUR + 200);
        MoveToEx(dcFond, -200, HAUTEUR / 2 + i * CASE, NULL);
        LineTo(dcFond, LARGEUR + 200, HAUTEUR / 2 + i * CASE);
    }
    GdiFlush();
}

/* Pose un mot sur les cases du plateau incline */
void motSurPlateau(HDC dc, const char *mot, int colonne, int ligne)
{
    int i;
    repere(dc, ANGLE, LARGEUR / 2, HAUTEUR / 2);
    for (i = 0; mot[i] != '\0'; i++)
        if (mot[i] != ' ')
            pieceLettre(dc, mot[i], LARGEUR / 2 + (colonne + i) * CASE + 4,
                        HAUTEUR / 2 + ligne * CASE + 4, CASE - 8, BOIS_NORMAL);
    repere(dc, 0, 0, 0);
}

/* ------------------------------------------------------------------ */
/* 5. LES ECRANS                                                      */
/* ------------------------------------------------------------------ */

void dessinerMenu(HDC dc)
{
    wchar_t t[80];

    motSurPlateau(dc, "OUT", -3, -4);
    motSurPlateau(dc, "SPELL", -2, -3);

    etiquette(dc, tr(L"Niveau", L"Level"), 190, 242, 24, BLANC);
    bouton(dc, tr(L"Facile", L"Easy"),    300, 220, 170, 44, 20, ACTION_NIVEAU + FACILE,
           options.niveau == FACILE);
    bouton(dc, tr(L"Moyen", L"Medium"),     490, 220, 170, 44, 20, ACTION_NIVEAU + MOYEN,
           options.niveau == MOYEN);
    bouton(dc, tr(L"Difficile", L"Hard"), 680, 220, 170, 44, 20, ACTION_NIVEAU + DIFFICILE,
           options.niveau == DIFFICILE);

    etiquette(dc, tr(L"Langue", L"Language"), 190, 306, 24, BLANC);
    bouton(dc, tr(L"Fran\u00e7ais", L"French"), 300, 284, 170, 44, 20, ACTION_LANGUE + FRANCAIS,
           options.langue == FRANCAIS);
    bouton(dc, tr(L"Anglais", L"English"),  490, 284, 170, 44, 20, ACTION_LANGUE + ANGLAIS,
           options.langue == ANGLAIS);

    etiquette(dc, tr(L"Qui commence", L"Who starts"), 190, 370, 24, BLANC);
    bouton(dc, tr(L"Vous", L"You"), 300, 348, 170, 44, 20, ACTION_PREMIER + HUMAIN,
           options.premier == HUMAIN);
    bouton(dc, tr(L"IA", L"AI"),   490, 348, 170, 44, 20, ACTION_PREMIER + IA,
           options.premier == IA);

    bouton(dc, tr(L"JOUER", L"PLAY"), 360, 425, 240, 72, 36, ACTION_JOUER, 0);
    bouton(dc, tr(L"R\u00e8gles", L"Rules"), 300, 522, 170, 44, 20, ACTION_REGLES, 0);
    bouton(dc, tr(L"Quitter", L"Quit"),     490, 522, 170, 44, 20, ACTION_QUITTER, 0);

    wsprintfW(t, tr(L"Score    Vous : %d    |    IA : %d", L"Score    You: %d    |    AI: %d"), scores.humain, scores.ia);
    etiquette(dc, t, LARGEUR / 2, 606, 22, JAUNE);
}

void dessinerRegles(HDC dc)
{
    static const wchar_t *lignes[] = {
        L"Chacun ajoute une lettre \u00e0 son tour.",
        L"Il doit toujours exister un mot qui commence par les lettres pos\u00e9es.",
        L"Un mot complet peut continuer : MISERABLE \u2192 MISERABLEMENT.",
        L"Celui qui termine un mot impossible \u00e0 prolonger gagne.",
        L"Une lettre qui ne m\u00e8ne \u00e0 aucun mot est bloqu\u00e9e : choisissez-en une autre.",
        L"\u00ab Dis ton mot ! \u00bb : si l'autre a un mot, vous perdez. Sinon, vous gagnez.",
        L"Vous avez 30 secondes par tour, sinon vous perdez.",
        L"Mots de 3 lettres ou plus, sans accents, pluriels ni conjugaisons."
    };
    static const wchar_t *lignesEn[] = {
        L"Each player adds one letter in turn.",
        L"There must always be a word starting with the letters on the board.",
        L"A complete word can go on: MISER \u2192 MISERABLE \u2192 MISERABLENESS.",
        L"Whoever finishes a word that cannot be extended wins.",
        L"A letter that leads to no word is blocked: choose another one.",
        L"\"Say your word!\": if the other has a word, you lose. If not, you win.",
        L"You have 30 seconds per turn, otherwise you lose.",
        L"Words of 3 letters or more, without regular plurals."
    };
    int i;

    texte(dc, tr(L"COMMENT JOUER", L"HOW TO PLAY"), LARGEUR / 2, 64, 54, NOIR, 6);
    for (i = 0; i < 8; i++) {
        pieceBois(dc, 80, 118 + i * 54, 800, 44, BOIS_NORMAL);
        texte(dc, tr(lignes[i], lignesEn[i]), LARGEUR / 2, 140 + i * 54, 20, NOIR, 0);
    }
    bouton(dc, tr(L"Retour", L"Back"), 395, 570, 170, 48, 22, ACTION_MENU, 0);
}

/*
 * Dessine un mot, avec une taille adaptee a sa longueur.
 *  jaune1 : indice de la premiere lettre en jaune
 *  vide   : 1 pour ajouter une case vide a remplir
 */
void dessinerMot(HDC dc, const char *mot, int jaune1, int vide)
{
    int i, lg = (int)strlen(mot), nb = lg + vide;
    int cote, x, y;

    if (nb == 0) return;
    cote = min(84, 860 / nb);
    x = LARGEUR / 2 - nb * cote / 2;
    y = 215 - cote / 2;

    repere(dc, ANGLE / 2, LARGEUR / 2, 215);
    for (i = 0; i < lg; i++)
        pieceLettre(dc, mot[i], x + i * cote + 2, y, cote - 5,
                    i >= jaune1 ? BOIS_CHOISI : BOIS_NORMAL);
    if (vide)
        rectangleRond(dc, x + lg * cote + 2, y, cote - 5, cote - 5, 12,
                      RGB(16, 66, 28));
    repere(dc, 0, 0, 0);
}

void dessinerScores(HDC dc)
{
    wchar_t t[40];
    pieceBois(dc, 40, 34, 170, 60, BOIS_NORMAL);
    wsprintfW(t, tr(L"VOUS : %d", L"YOU: %d"), scores.humain);
    texte(dc, t, 125, 64, 26, NOIR, 0);
    pieceBois(dc, LARGEUR - 210, 34, 170, 60, BOIS_NORMAL);
    wsprintfW(t, tr(L"IA : %d", L"AI: %d"), scores.ia);
    texte(dc, t, LARGEUR - 125, 64, 26, NOIR, 0);
}

int tempsRestant(void)
{
    int r = TEMPS_MAX - (int)((GetTickCount() - partie.debutTour) / 1000);
    return r < 0 ? 0 : r;
}

/* Nombre de secondes et barre qui diminue */
void dessinerMinuteur(HDC dc)
{
    wchar_t t[20];
    int reste = tempsRestant();

    wsprintfW(t, L"%d s", reste);
    texte(dc, t, LARGEUR / 2, 50, 40, reste <= 10 ? ROUGE : NOIR, 4);
    rectangleRond(dc, 330, 84, 300, 14, 14, RGB(14, 58, 24));
    if (reste > 0)
        rectangleRond(dc, 330, 84, max(14, 300 * reste / TEMPS_MAX), 14, 14,
                      reste <= 10 ? RGB(230, 80, 60) : VERT_CLAIR);
}

/* Clavier de lettres en bois : 2 rangees de 13 */
void dessinerClavier(HDC dc, int actif)
{
    int i, x, y, style;

    for (i = 0; i < NB_LETTRES; i++) {
        x = 66 + (i % 13) * 64;
        y = 400 + (i / 13) * 68;
        style = BOIS_NORMAL;
        if (partie.refusee[i]) style = BOIS_ROUGE;
        else if (!actif)       style = BOIS_SOMBRE;
        if (actif && !partie.refusee[i]) {
            Bouton *b = &boutons[nbBoutons++];
            b->x = x; b->y = y; b->l = 58; b->h = 58;
            b->action = ACTION_LETTRE + i;
            if (survol == b->action) y -= 3;
        }
        pieceLettre(dc, (char)('A' + i), x, y, 58, style);
    }
}

void dessinerJeu(HDC dc)
{
    wchar_t t[100];

    dessinerScores(dc);
    if (partie.tour == HUMAIN)
        dessinerMinuteur(dc);
    else
        texte(dc, tr(L"L'IA r\u00e9fl\u00e9chit...", L"AI is thinking..."), LARGEUR / 2, 60, 32, NOIR, 4);

    dessinerMot(dc, partie.mot, partie.lg - 1, 1);

    /* Messages */
    if (partie.tour == HUMAIN)
        etiquette(dc, tr(L"\u00c0 vous : choisissez une lettre", L"Your turn: choose a letter"), LARGEUR / 2, 312,
                  24, BLANC);
    if (partie.derniereRefusee >= 0) {
        wsprintfW(t, tr(L"%c est bloqu\u00e9e : aucun mot possible. "
                         L"Choisissez une autre lettre.",
                         L"%c is blocked: no possible word. "
                         L"Choose another letter."),
                  L'A' + partie.derniereRefusee);
        etiquette(dc, t, LARGEUR / 2, 354, 22, RGB(255, 170, 150));
    } else if (partie.n->finMot) {
        etiquette(dc, tr(L"C'est d\u00e9j\u00e0 un mot, mais on peut le prolonger !", L"Already a word, but it can still be extended!"),
                  LARGEUR / 2, 354, 22, JAUNE);
    }

    dessinerClavier(dc, partie.tour == HUMAIN);
    if (partie.tour == HUMAIN && partie.lg > 0) {
        bouton(dc, tr(L"Dis ton mot !", L"Say your word!"), 270, 556, 210, 48, 22, ACTION_DEFIER, 0);
        bouton(dc, tr(L"Abandonner", L"Give up"),    500, 556, 190, 48, 20, ACTION_ABANDON, 0);
    } else {
        bouton(dc, tr(L"Abandonner", L"Give up"),    385, 556, 190, 48, 20, ACTION_ABANDON, 0);
    }
}

/* L'IA a demande son mot a l'humain : il doit le taper en entier */
void dessinerDefi(HDC dc)
{
    dessinerScores(dc);
    dessinerMinuteur(dc);
    dessinerMot(dc, partie.reponse, partie.lg, 1);

    texte(dc, tr(L"L'IA : \u00ab Dis ton mot ! \u00bb", L"AI: \"Say your word!\""), LARGEUR / 2, 312, 36, ROUGE, 4);
    if (partie.reponseFausse == 2)
        etiquette(dc, tr(L"Trop court : ajoutez au moins une lettre.", L"Too short: add at least one letter."),
                  LARGEUR / 2, 358, 22, RGB(255, 170, 150));
    else if (partie.reponseFausse)
        etiquette(dc, tr(L"Ce mot n'est pas dans le dictionnaire. Essayez encore.", L"This word is not in the dictionary. Try again."),
                  LARGEUR / 2, 358, 22, RGB(255, 170, 150));
    else
        etiquette(dc, tr(L"Terminez le mot que vous aviez en t\u00eate, puis validez.", L"Finish the word you had in mind, then confirm."),
                  LARGEUR / 2, 358, 22, BLANC);

    dessinerClavier(dc, 1);
    bouton(dc, tr(L"Effacer", L"Delete"), 270, 556, 190, 48, 22, ACTION_EFFACER, 0);
    bouton(dc, tr(L"VALIDER", L"CONFIRM"), 480, 556, 210, 48, 24, ACTION_VALIDER, 0);
}

void dessinerFin(HDC dc)
{
    wchar_t t[160];
    const wchar_t *phrase = L"";
    int i, avecExemple = 1;

    dessinerScores(dc);
    if (partie.raison == FIN_IA_SAIT)
        dessinerMot(dc, partie.exemple, partie.lg, 0);
    else if (partie.raison == FIN_REPONSE_OK)
        dessinerMot(dc, partie.reponse, partie.lg, 0);
    else if (partie.lg > 0)
        dessinerMot(dc, partie.mot, partie.lg - 1, partie.raison != FIN_MOT);

    texte(dc, partie.gagnant == HUMAIN ? tr(L"VOUS AVEZ GAGN\u00c9 !", L"YOU WIN!")
                                       : tr(L"L'IA A GAGN\u00c9 !", L"THE AI WINS!"),
          LARGEUR / 2, 345, 60, partie.gagnant == HUMAIN ? NOIR : ROUGE, 6);

    switch (partie.raison) {
    case FIN_MOT:
        phrase = tr(L"Ce mot est impossible \u00e0 prolonger.", L"This word cannot be extended.");
        avecExemple = 0;
        break;
    case FIN_IA_SAIT:
        phrase = tr(L"L'IA avait bien un mot en t\u00eate.", L"The AI did have a word in mind.");
        avecExemple = 0;
        break;
    case FIN_REPONSE_OK:
        phrase = tr(L"Vous aviez bien un mot en t\u00eate : le d\u00e9fi de l'IA \u00e9choue.", L"You did have a word in mind: the AI's challenge fails.");
        avecExemple = 0;
        break;
    case FIN_IA_BLUFF:      phrase = tr(L"L'IA n'avait pas de mot en t\u00eate !", L"The AI had no word in mind!"); break;
    case FIN_REPONSE_RATEE: phrase = tr(L"Vous n'avez pas donn\u00e9 de mot.", L"You did not give a word."); break;
    case FIN_TEMPS:         phrase = tr(L"Temps \u00e9coul\u00e9 !", L"Time's up!"); break;
    case FIN_ABANDON:       phrase = tr(L"Vous avez abandonn\u00e9.", L"You gave up."); break;
    }
    etiquette(dc, phrase, LARGEUR / 2, 410, 24, BLANC);

    if (avecExemple) {
        lstrcpyW(t, tr(L"Un mot possible \u00e9tait : ", L"A possible word was: "));
        i = lstrlenW(t);
        MultiByteToWideChar(CP_ACP, 0, partie.exemple, -1, t + i, 160 - i);
        CharUpperW(t + i);
        etiquette(dc, t, LARGEUR / 2, 450, 24, JAUNE);
    }
    bouton(dc, tr(L"REJOUER", L"REPLAY"), 250, 492, 220, 66, 30, ACTION_JOUER, 0);
    bouton(dc, L"MENU",    490, 492, 220, 66, 30, ACTION_MENU, 0);
}

/* Dessine l'ecran actuel en memoire, puis le copie dans la fenetre */
void dessiner(HDC dcFenetre)
{
    int L = LARGEUR * ECHELLE, H = HAUTEUR * ECHELLE;

    ModifyWorldTransform(dcFond, NULL, MWT_IDENTITY);
    ModifyWorldTransform(dcImage, NULL, MWT_IDENTITY);
    BitBlt(dcImage, 0, 0, L, H, dcFond, 0, 0, SRCCOPY);
    repere(dcImage, 0, 0, 0);
    nbBoutons = 0;

    switch (ecran) {
    case ECRAN_MENU:   dessinerMenu(dcImage);   break;
    case ECRAN_REGLES: dessinerRegles(dcImage); break;
    case ECRAN_JEU:    dessinerJeu(dcImage);    break;
    case ECRAN_DEFI:   dessinerDefi(dcImage);   break;
    case ECRAN_FIN:    dessinerFin(dcImage);    break;
    }

    ModifyWorldTransform(dcImage, NULL, MWT_IDENTITY);
    SetStretchBltMode(dcFenetre, HALFTONE);
    SetBrushOrgEx(dcFenetre, 0, 0, NULL);
    StretchBlt(dcFenetre, 0, 0, LARGEUR, HAUTEUR, dcImage, 0, 0, L, H, SRCCOPY);
}

void rafraichir(void)
{
    InvalidateRect(fenetre, NULL, FALSE);
}

/* ------------------------------------------------------------------ */
/* 6. DEROULEMENT D'UNE PARTIE                                        */
/* ------------------------------------------------------------------ */

void commencerTour(int joueur)
{
    partie.tour = joueur;
    partie.debutTour = GetTickCount();
    partie.derniereRefusee = -1;
    memset(partie.refusee, 0, sizeof partie.refusee);
}

void commencerPartie(void)
{
    memset(&partie, 0, sizeof partie);
    partie.n = racine;
    commencerTour(options.premier);
    ecran = ECRAN_JEU;
}

void finirPartie(int gagnant, int raison)
{
    partie.gagnant = gagnant;
    partie.raison = raison;
    if (gagnant == HUMAIN) scores.humain++;
    else                   scores.ia++;

    /* Mot a montrer au joueur (l'IA a deja donne le sien : FIN_IA_SAIT) */
    if (raison != FIN_MOT && raison != FIN_IA_SAIT) {
        strcpy(partie.exemple, partie.mot);
        chercherMot(partie.n, partie.exemple, partie.lg, DIFFICILE);
    }
    ecran = ECRAN_FIN;
}

/* DEFI de l'humain : l'IA doit donner un mot qu'elle connait */
void defierIA(void)
{
    if (partie.tour != HUMAIN || partie.lg == 0) return;
    strcpy(partie.exemple, partie.mot);
    if (chercherMot(partie.n, partie.exemple, partie.lg, options.niveau))
        finirPartie(IA, FIN_IA_SAIT);
    else
        finirPartie(HUMAIN, FIN_IA_BLUFF);
}

/* DEFI de l'IA : l'humain a 30 secondes pour taper son mot */
void defierHumain(void)
{
    commencerTour(HUMAIN);
    strcpy(partie.reponse, partie.mot);
    partie.lgReponse = partie.lg;
    partie.reponseFausse = 0;
    ecran = ECRAN_DEFI;
}

void ajouterLettreReponse(int lettre)
{
    if (partie.lgReponse >= LG_MAX) return;
    partie.reponse[partie.lgReponse++] = (char)('a' + lettre);
    partie.reponse[partie.lgReponse] = '\0';
    partie.reponseFausse = 0;
}

/* On ne peut pas effacer les lettres deja posees sur le plateau */
void effacerLettreReponse(void)
{
    if (partie.lgReponse > partie.lg)
        partie.reponse[--partie.lgReponse] = '\0';
    partie.reponseFausse = 0;
}

/* Le mot doit exister et etre plus long que les lettres posees */
void validerReponse(void)
{
    const Noeud *n = racine;
    int i;

    for (i = 0; i < partie.lgReponse && n != NULL; i++)
        n = n->fils[partie.reponse[i] - 'a'];

    if (partie.lgReponse == partie.lg)
        partie.reponseFausse = 2;          /* il faut ajouter des lettres */
    else if (n != NULL && n->finMot)
        finirPartie(HUMAIN, FIN_REPONSE_OK);
    else
        partie.reponseFausse = 1;          /* il peut reessayer */
}

/* Pose une lettre : on descend d'un niveau dans le trie */
void poserLettre(int lettre)
{
    if (partie.n->fils[lettre] == NULL) {      /* lettre bloquee */
        partie.refusee[lettre] = 1;
        partie.derniereRefusee = lettre;
        return;
    }
    partie.mot[partie.lg++] = (char)('a' + lettre);
    partie.mot[partie.lg] = '\0';
    partie.n = partie.n->fils[lettre];

    if (estFeuille(partie.n))                  /* impossible a prolonger */
        finirPartie(partie.tour, FIN_MOT);
    else
        commencerTour(partie.tour == HUMAIN ? IA : HUMAIN);
}

/* Appelee regulierement : fait jouer l'IA et surveille le temps */
void miseAJour(void)
{
    if (ecran != ECRAN_JEU && ecran != ECRAN_DEFI) return;

    if (partie.tour == IA) {
        if (GetTickCount() - partie.debutTour >= DELAI_IA) {
            if (iaVeutDefier(partie.n, partie.lg, options.niveau))
                defierHumain();
            else
                poserLettre(choisirLettreIA(partie.n, options.niveau));
            rafraichir();
        }
    } else if (tempsRestant() == 0) {
        finirPartie(IA, ecran == ECRAN_DEFI ? FIN_REPONSE_RATEE : FIN_TEMPS);
        rafraichir();
    } else if (tempsRestant() != dernierReste) {
        dernierReste = tempsRestant();
        rafraichir();
    }
}

/* Change de dictionnaire ; garde l'ancien si le fichier manque */
int changerLangue(int langue)
{
    Noeud *nouveau = chargerDictionnaire(langue);

    if (nouveau == NULL || estFeuille(nouveau)) {
        libererTrie(nouveau);
        MessageBoxW(fenetre, L"Dictionnaire introuvable.\n"
                    L"Placez fr.txt et en.txt dans le dossier du projet, "
                    L"\u00e0 c\u00f4t\u00e9 de main.c.",
                    L"OutSpell", MB_OK | MB_ICONERROR);
        return 0;
    }
    libererTrie(racine);
    racine = nouveau;
    options.langue = langue;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 7. FENETRE ET EVENEMENTS                                           */
/* ------------------------------------------------------------------ */

void executer(int action)
{
    if (action >= ACTION_LETTRE) {
        if (ecran == ECRAN_JEU && partie.tour == HUMAIN)
            poserLettre(action - ACTION_LETTRE);
        else if (ecran == ECRAN_DEFI)
            ajouterLettreReponse(action - ACTION_LETTRE);
    }
    else if (action >= ACTION_PREMIER) options.premier = action - ACTION_PREMIER;
    else if (action >= ACTION_LANGUE) {
        if (action - ACTION_LANGUE != options.langue)
            changerLangue(action - ACTION_LANGUE);
    }
    else if (action >= ACTION_NIVEAU)  options.niveau = action - ACTION_NIVEAU;
    else if (action == ACTION_JOUER)   commencerPartie();
    else if (action == ACTION_MENU)    ecran = ECRAN_MENU;
    else if (action == ACTION_REGLES)  ecran = ECRAN_REGLES;
    else if (action == ACTION_ABANDON) finirPartie(IA, FIN_ABANDON);
    else if (action == ACTION_DEFIER)  defierIA();
    else if (action == ACTION_VALIDER) validerReponse();
    else if (action == ACTION_EFFACER) effacerLettreReponse();
    else if (action == ACTION_QUITTER) DestroyWindow(fenetre);
    rafraichir();
}

/* Renvoie l'action du bouton situe sous la souris */
int actionSous(int x, int y)
{
    int i;
    for (i = 0; i < nbBoutons; i++)
        if (x >= boutons[i].x && x < boutons[i].x + boutons[i].l &&
            y >= boutons[i].y && y < boutons[i].y + boutons[i].h)
            return boutons[i].action;
    return ACTION_AUCUNE;
}

LRESULT CALLBACK gererEvenement(HWND h, UINT msg, WPARAM w, LPARAM l)
{
    PAINTSTRUCT ps;
    int a;

    switch (msg) {
    case WM_PAINT:
        dessiner(BeginPaint(h, &ps));
        EndPaint(h, &ps);
        return 0;
    case WM_ERASEBKGND:                 /* evite le clignotement */
        return 1;
    case WM_TIMER:
        miseAJour();
        return 0;
    case WM_MOUSEMOVE:
        a = actionSous((short)LOWORD(l), (short)HIWORD(l));
        if (a != survol) { survol = a; rafraichir(); }
        return 0;
    case WM_LBUTTONDOWN:
        a = actionSous((short)LOWORD(l), (short)HIWORD(l));
        if (a != ACTION_AUCUNE) executer(a);
        return 0;
    case WM_CHAR:                       /* clavier de l'ordinateur */
        if (w >= 'A' && w <= 'Z') w = w - 'A' + 'a';
        if (w >= 'a' && w <= 'z' && (ecran == ECRAN_JEU || ecran == ECRAN_DEFI))
            executer(ACTION_LETTRE + (int)(w - 'a'));
        else if (w == 13 && (ecran == ECRAN_MENU || ecran == ECRAN_FIN))
            executer(ACTION_JOUER);
        else if (w == 13 && ecran == ECRAN_DEFI)
            executer(ACTION_VALIDER);
        else if (w == 8 && ecran == ECRAN_DEFI)
            executer(ACTION_EFFACER);
        else if (w == 27 && (ecran == ECRAN_JEU || ecran == ECRAN_DEFI))
            executer(ACTION_ABANDON);
        else if (w == 27 && ecran != ECRAN_MENU)
            executer(ACTION_MENU);
        return 0;
    case WM_DESTROY:
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(h, msg, w, l);
}

int main(void)
{
    WNDCLASSW c;
    MSG msg;
    DWORD style = WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX;
    RECT r = { 0, 0, LARGEUR, HAUTEUR };

    srand((unsigned)time(NULL));
    if (!changerLangue(FRANCAIS)) return 1;
    creerFond();

    ZeroMemory(&c, sizeof c);
    c.lpfnWndProc = gererEvenement;
    c.hInstance = GetModuleHandleW(NULL);
    c.hCursor = LoadCursor(NULL, IDC_ARROW);
    c.lpszClassName = L"OutSpell";
    RegisterClassW(&c);

    AdjustWindowRect(&r, style, FALSE);
    fenetre = CreateWindowW(c.lpszClassName, L"OutSpell - Vous vs IA",
                            style, CW_USEDEFAULT, CW_USEDEFAULT,
                            r.right - r.left, r.bottom - r.top,
                            NULL, NULL, c.hInstance, NULL);
    if (fenetre == NULL) return 1;
    ShowWindow(fenetre, SW_SHOW);
    SetTimer(fenetre, 1, 50, NULL);     /* miseAJour() toutes les 50 ms */

    while (GetMessageW(&msg, NULL, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }
    libererTrie(racine);
    return 0;
}
