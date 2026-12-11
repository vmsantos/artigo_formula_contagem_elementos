# Animações em Manim

Cenas em [Manim Community](https://www.manim.community/) que mostram a fórmula do artigo:

| Cena | O que mostra |
|------|--------------|
| `Grade5x4` | os 25 palitos horizontais e os 24 verticais da grade 5 × 4, chegando a 49 e a `N = 2xy + x + y` |
| `GradesQuadradas` | a leitura da forma original: média das grades 5 × 5 (60) e 4 × 4 (40), menos `(y − x)² = 1` |
| `Rejunte` | a parede 10 × 8: juntas (5,34 L), os 99 cruzamentos que faltavam (5,439 L) e a margem de 10% (5,98 L) |
| `VideoCompleto` | as três cenas em sequência, com abertura e fechamento (cerca de 42 s) |

O vídeo já renderizado está em [`video/formula-contagem.mp4`](video/formula-contagem.mp4) (1920 × 1080, 30 fps).

As cenas usam só `Text`, sem LaTeX, então basta o Manim e o ffmpeg.

## Rodar no notebook (fish)

```fish
# dependências do sistema (Ubuntu/Debian)
sudo apt install ffmpeg libcairo2-dev libpango1.0-dev pkg-config python3-dev

# ambiente virtual com o Manim
python3 -m venv ~/.venvs/manim
source ~/.venvs/manim/bin/activate.fish
pip install -r manim/requirements.txt

# prévia rápida (480p, abre o vídeo ao terminar)
manim -pql manim/cenas.py Grade5x4

# vídeo completo em 1080p a 30 fps
manim -qh --fps 30 manim/cenas.py VideoCompleto
```

O resultado fica em `media/videos/cenas/<qualidade>/`. Se o `pip install` falhar no `manimpango`, falta o `libpango1.0-dev` (ou o `pkg-config`).

A fonte usada é a Inter; se ela não estiver instalada, o Pango cai numa fonte sans parecida. Para trocar, mude `FONTE` no começo de `cenas.py`.
