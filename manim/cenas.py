"""Animações da fórmula de contagem de elementos em grades retangulares.

Usa só Text (Pango), sem LaTeX, para rodar em qualquer máquina com o Manim
Community instalado. Veja manim/README.md para os comandos.

Cenas:
  Grade5x4         contagem direta dos 49 palitos da grade 5 × 4
  GradesQuadradas  a leitura da forma original com as grades 5 × 5 e 4 × 4
  Rejunte          juntas, cruzamentos e o volume de 5,34 L → 5,439 L
  VideoCompleto    as três cenas em sequência, com abertura e fechamento
"""

from manim import (
    DOWN,
    LEFT,
    RIGHT,
    UP,
    Create,
    FadeIn,
    FadeOut,
    LaggedStart,
    Line,
    ReplacementTransform,
    Scene,
    Square,
    Rectangle,
    Text,
    VGroup,
    Write,
    config,
)

FONTE = "Inter"
FUNDO = "#0f1419"
COR_H = "#4fc3f7"  # segmentos horizontais
COR_V = "#ffb74d"  # segmentos verticais
COR_TXT = "#e8eaed"
COR_SUAVE = "#9aa0a6"
COR_PECA = "#3c4450"
COR_JUNTA = "#26a69a"
COR_CRUZ = "#ef5350"
COR_OK = "#81c784"

config.background_color = FUNDO


def texto(s, tam=32, cor=COR_TXT, peso="NORMAL"):
    return Text(s, font=FONTE, font_size=tam, color=cor, weight=peso)


def palito(p0, p1, cor, largura=7, encurta=0.82):
    linha = Line(p0, p1, color=cor, stroke_width=largura)
    linha.scale(encurta)
    return linha


def grade(x, y, u, cor_h=COR_H, cor_v=COR_V, largura=7):
    """Devolve (linhas_horizontais, linhas_verticais).

    linhas_horizontais[j] tem os x palitos da linha j (j = 0..y);
    linhas_verticais[i] tem os y palitos da coluna i (i = 0..x).
    A grade fica centrada na origem.
    """
    ox, oy = -x * u / 2, -y * u / 2

    def pt(i, j):
        return [ox + i * u, oy + j * u, 0]

    hs = VGroup(
        *[
            VGroup(*[palito(pt(i, j), pt(i + 1, j), cor_h, largura) for i in range(x)])
            for j in range(y + 1)
        ]
    )
    vs = VGroup(
        *[
            VGroup(*[palito(pt(i, j), pt(i, j + 1), cor_v, largura) for j in range(y)])
            for i in range(x + 1)
        ]
    )
    return hs, vs


def troca(cena, antigo, novo, tempo=0.25):
    novo.move_to(antigo, aligned_edge=LEFT)
    cena.play(ReplacementTransform(antigo, novo), run_time=tempo)
    return novo


# ---------------------------------------------------------------- abertura


def cena_abertura(c):
    titulo = texto("Contando palitos numa grade", 52, peso="BOLD")
    sub = texto("N = 2xy + x + y", 40, COR_H).next_to(titulo, DOWN, buff=0.5)
    c.play(Write(titulo), run_time=1.2)
    c.play(FadeIn(sub, shift=UP * 0.2), run_time=0.8)
    c.wait(1.2)
    c.play(FadeOut(titulo), FadeOut(sub), run_time=0.6)


# ---------------------------------------------------------- grade 5 × 4


def cena_grade(c):
    x, y, u = 5, 4, 1.05
    hs, vs = grade(x, y, u)
    bloco = VGroup(hs, vs).shift(LEFT * 3.2 + DOWN * 0.3)

    cab = texto("Grade 5 × 4", 40, peso="BOLD").to_edge(UP, buff=0.5)
    c.play(FadeIn(cab), run_time=0.5)

    rot_h = texto("horizontais:", 32, COR_H)
    rot_v = texto("verticais:", 32, COR_V)
    rot_t = texto("total:", 34, COR_TXT, "BOLD")
    rotulos = VGroup(rot_h, rot_v, rot_t).arrange(DOWN, aligned_edge=LEFT, buff=0.75)
    rotulos.move_to(RIGHT * 2.4 + UP * 1.1)
    n_h = texto("0", 32, COR_H).next_to(rot_h, RIGHT, buff=0.3)
    n_v = texto("0", 32, COR_V).next_to(rot_v, RIGHT, buff=0.3)
    c.play(FadeIn(rot_h), FadeIn(n_h), run_time=0.4)

    # linhas horizontais, uma por vez
    for j, linha in enumerate(hs):
        c.play(LaggedStart(*[Create(p) for p in linha], lag_ratio=0.15), run_time=0.45)
        n_h = troca(c, n_h, texto(str(x * (j + 1)), 32, COR_H), 0.2)
    det_h = texto("(y + 1)·x = 5·5", 24, COR_SUAVE).next_to(rot_h, DOWN, buff=0.12, aligned_edge=LEFT)
    c.play(FadeIn(det_h), run_time=0.3)

    c.play(FadeIn(rot_v), FadeIn(n_v), run_time=0.3)
    for i, coluna in enumerate(vs):
        c.play(LaggedStart(*[Create(p) for p in coluna], lag_ratio=0.15), run_time=0.4)
        n_v = troca(c, n_v, texto(str(y * (i + 1)), 32, COR_V), 0.2)
    det_v = texto("(x + 1)·y = 6·4", 24, COR_SUAVE).next_to(rot_v, DOWN, buff=0.12, aligned_edge=LEFT)
    c.play(FadeIn(det_v), run_time=0.3)

    n_t = texto("25 + 24 = 49", 34, COR_TXT, "BOLD").next_to(rot_t, RIGHT, buff=0.3)
    c.play(FadeIn(rot_t), Write(n_t), run_time=0.8)

    formula = VGroup(
        texto("N = x(y + 1) + y(x + 1)", 34),
        texto("= 2xy + x + y", 34, COR_OK),
    ).arrange(DOWN, aligned_edge=LEFT, buff=0.25)
    formula.next_to(rotulos, DOWN, buff=1.0, aligned_edge=LEFT)
    c.play(Write(formula[0]), run_time=0.9)
    c.play(Write(formula[1]), run_time=0.7)
    c.wait(1.5)
    c.play(*[FadeOut(m) for m in [cab, bloco, rotulos, n_h, n_v, n_t, det_h, det_v, formula]], run_time=0.6)


# ------------------------------------------------------ grades quadradas


def cena_quadradas(c):
    cab = texto("De onde vem a forma original?", 40, peso="BOLD").to_edge(UP, buff=0.45)
    orig = texto("F = [(x² + x) + (y² + y)] − (y − x)²", 34, COR_H).next_to(cab, DOWN, buff=0.35)
    c.play(FadeIn(cab), run_time=0.4)
    c.play(Write(orig), run_time=1.0)

    u = 0.55
    h5, v5 = grade(5, 5, u, largura=5)
    h4, v4 = grade(4, 4, u, largura=5)
    g5 = VGroup(h5, v5).move_to(LEFT * 4.7 + DOWN * 0.6)
    g4 = VGroup(h4, v4).move_to(LEFT * 1.1 + DOWN * 0.8)
    l5 = texto("5 × 5: 60 palitos", 28).next_to(g5, DOWN, buff=0.3)
    l4 = texto("4 × 4: 40 palitos", 28).next_to(g4, DOWN, buff=0.3)
    c.play(Create(g5), Create(g4), run_time=1.6)
    c.play(FadeIn(l5), FadeIn(l4), run_time=0.5)

    passos = VGroup(
        texto("x² + x = 30 = 60 ÷ 2", 28, COR_SUAVE),
        texto("y² + y = 20 = 40 ÷ 2", 28, COR_SUAVE),
        texto("média: (60 + 40) ÷ 2 = 50", 30),
        texto("correção: (4 − 5)² = 1", 30, COR_CRUZ),
        texto("50 − 1 = 49 = N(5, 4)", 34, COR_OK, "BOLD"),
    ).arrange(DOWN, aligned_edge=LEFT, buff=0.32)
    passos.next_to(g4, RIGHT, buff=0.9).shift(UP * 0.1)
    for p in passos:
        c.play(FadeIn(p, shift=LEFT * 0.2), run_time=0.55)
    c.wait(0.4)

    leitura = texto(
        "metade das grades quadradas, menos o excesso (y − x)²", 26, COR_SUAVE
    ).to_edge(DOWN, buff=0.35)
    c.play(FadeIn(leitura), run_time=0.5)
    c.wait(1.6)
    c.play(*[FadeOut(m) for m in [cab, orig, g5, g4, l5, l4, passos, leitura]], run_time=0.6)


# ---------------------------------------------------------------- rejunte


def cena_rejunte(c):
    x, y = 10, 8
    s, g = 0.44, 0.11  # peça e junta na tela (junta exagerada para aparecer)
    larg = x * s + (x + 1) * g
    alt = y * s + (y + 1) * g
    ox, oy = -larg / 2, -alt / 2

    def x0(i):  # borda esquerda da peça i
        return ox + g + i * (s + g)

    def y0(j):
        return oy + g + j * (s + g)

    pecas = VGroup(
        *[
            Square(s, fill_color=COR_PECA, fill_opacity=1, stroke_width=0).move_to(
                [x0(i) + s / 2, y0(j) + s / 2, 0]
            )
            for j in range(y)
            for i in range(x)
        ]
    )
    # canais horizontais: x(y+1) = 90; verticais: y(x+1) = 88
    canais_h = VGroup(
        *[
            Rectangle(width=s, height=g, fill_color=COR_JUNTA, fill_opacity=1, stroke_width=0).move_to(
                [x0(i) + s / 2, oy + j * (s + g) + g / 2, 0]
            )
            for j in range(y + 1)
            for i in range(x)
        ]
    )
    canais_v = VGroup(
        *[
            Rectangle(width=g, height=s, fill_color=COR_JUNTA, fill_opacity=1, stroke_width=0).move_to(
                [ox + i * (s + g) + g / 2, y0(j) + s / 2, 0]
            )
            for i in range(x + 1)
            for j in range(y)
        ]
    )
    cruz = VGroup(
        *[
            Square(g, fill_color=COR_CRUZ, fill_opacity=1, stroke_width=0).move_to(
                [ox + i * (s + g) + g / 2, oy + j * (s + g) + g / 2, 0]
            )
            for j in range(y + 1)
            for i in range(x + 1)
        ]
    )
    painel = VGroup(pecas, canais_h, canais_v, cruz).to_edge(LEFT, buff=0.5).shift(DOWN * 0.4)

    cab = texto("Rejunte: parede 10 × 8, peça de 0,3 m", 36, peso="BOLD").to_edge(UP, buff=0.4)
    nota = texto("juntas de 1 cm × 1 cm (largura exagerada no desenho)", 22, COR_SUAVE).next_to(cab, DOWN, buff=0.15)
    c.play(FadeIn(cab), FadeIn(nota), run_time=0.5)
    c.play(LaggedStart(*[FadeIn(p) for p in pecas], lag_ratio=0.01), run_time=1.0)

    info = VGroup(
        texto("juntas: 2·10·8 + 10 + 8 = 178", 26),
        texto("comprimento: 178 × 0,3 m = 53,4 m", 26),
        texto("volume estimado: 5,34 L", 30, COR_JUNTA, "BOLD"),
    ).arrange(DOWN, aligned_edge=LEFT, buff=0.3)
    info.next_to(painel, RIGHT, buff=0.6).align_to(painel, UP)

    c.play(
        LaggedStart(*[FadeIn(r) for r in canais_h], lag_ratio=0.01),
        LaggedStart(*[FadeIn(r) for r in canais_v], lag_ratio=0.01),
        run_time=1.4,
    )
    for linha in info:
        c.play(FadeIn(linha, shift=LEFT * 0.2), run_time=0.5)
    c.wait(0.6)

    falta = texto("faltaram os cruzamentos!", 26, COR_CRUZ, "BOLD").next_to(info, DOWN, buff=0.6, aligned_edge=LEFT)
    c.play(FadeIn(falta), run_time=0.4)
    c.play(LaggedStart(*[FadeIn(q, scale=2.5) for q in cruz], lag_ratio=0.015), run_time=1.6)

    ref = VGroup(
        texto("11 × 9 = 99 quadradinhos w²", 26, COR_CRUZ),
        texto("+ 0,099 L", 26, COR_CRUZ),
        texto("volume refinado: 5,439 L", 30, COR_OK, "BOLD"),
        texto("com 10% de margem: 5,98 L", 26, COR_TXT),
    ).arrange(DOWN, aligned_edge=LEFT, buff=0.28)
    ref.next_to(falta, DOWN, buff=0.3, aligned_edge=LEFT)
    for linha in ref:
        c.play(FadeIn(linha, shift=LEFT * 0.2), run_time=0.5)
    c.wait(1.8)
    c.play(*[FadeOut(m) for m in [cab, nota, painel, info, falta, ref]], run_time=0.6)


# ------------------------------------------------------------- fechamento


def cena_fechamento(c):
    linhas = VGroup(
        texto("N = 2xy + x + y", 48, COR_H, "BOLD"),
        texto("contagens e exemplos verificados em Lean 4 + Mathlib", 28, COR_SUAVE),
        texto("teste seus valores na calculadora do repositório", 28, COR_TXT),
    ).arrange(DOWN, buff=0.45)
    c.play(FadeIn(linhas[0], shift=UP * 0.2), run_time=0.7)
    c.play(FadeIn(linhas[1]), FadeIn(linhas[2]), run_time=0.7)
    c.wait(2.0)
    c.play(FadeOut(linhas), run_time=0.6)


# ----------------------------------------------------------------- cenas


class Grade5x4(Scene):
    def construct(self):
        cena_grade(self)


class GradesQuadradas(Scene):
    def construct(self):
        cena_quadradas(self)


class Rejunte(Scene):
    def construct(self):
        cena_rejunte(self)


class VideoCompleto(Scene):
    def construct(self):
        cena_abertura(self)
        cena_grade(self)
        cena_quadradas(self)
        cena_rejunte(self)
        cena_fechamento(self)
