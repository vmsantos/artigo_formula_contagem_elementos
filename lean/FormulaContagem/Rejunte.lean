import FormulaContagem.Contagem

/-!
# Etapas D, E e F — Comprimento, volume de rejunte e margem

Tudo aqui é feito em `ℝ`. As grandezas físicas (`L`, `w`, `p`) são números
reais; `x` e `y` continuam naturais e entram por coerção `ℕ → ℝ`.

## O que é definição, hipótese e teorema

* `comprimentoTotal`, `volume` e `comMargem` são **definições do modelo do
  artigo**. Não são provadas: são escolhas de modelagem.
* Hipóteses físicas (`0 < L`, `0 < w`, `0 < p`, `x + y > 0`, `0 ≤ m`) aparecem
  **explicitamente** só nos teoremas que precisam delas. As definições
  aceitam qualquer real, inclusive valores sem sentido físico.
* `volume_le_volumeReal` é um **teorema sobre um modelo geométrico mais fino**
  (extensão, não está no artigo).

## A questão das interseções (hipótese 4.2 do prompt)

Num revestimento real com peças de lado `L` e juntas de largura `w` (incluindo
as da borda), o rejunte ocupa o retângulo inteiro menos as peças:

    área = (xL + (x+1)w)(yL + (y+1)w) − xyL²
         = wL·N + w²(x+1)(y+1)          (`areaRejunte_eq`)

O primeiro termo é o modelo do artigo. O segundo são os `(x+1)(y+1)`
quadradinhos `w × w` nos cruzamentos das juntas. Conclusão:

* Com `L` = lado da peça (como no artigo), o modelo **não conta duas vezes**:
  ele **deixa de fora** os cruzamentos e subestima o volume
  (`volume_le_volumeReal`).
* Se alguém medir as juntas de eixo a eixo (`L + w`), aí sim há dupla
  contagem, e o excesso é exatamente `p·w²·(xy − 1)` (`volumeEixos_eq`).

## Consistência dimensional

Não há um sistema de unidades no Lean/Mathlib que use aqui. Como substituto
formal, provamos **homogeneidade**: escalando todas as medidas de comprimento
por `k`, o comprimento escala por `k` e o volume por `k³`
(`comprimentoTotal_homog`, `volume_homog`). É exatamente o que se espera de
uma grandeza com dimensão de comprimento e de volume.

## Táticas usadas

* `push_cast` transforma `((2*x*y + x + y : ℕ) : ℝ)` em `2*↑x*↑y + ↑x + ↑y`.
* `ring` fecha as identidades polinomiais.
* `positivity` prova que expressões como `(↑x + 1) * (↑y + 1)` são `≥ 0`.
* `linarith`/`nlinarith` fecham desigualdades lineares (ou com produtos dados).
-/

namespace FormulaContagem

noncomputable section

/-! ### Etapa D — Comprimento total das juntas -/

/-- **Definição do modelo:** cada segmento da grade tem comprimento `L`. -/
def comprimentoTotal (L : ℝ) (x y : ℕ) : ℝ := L * (N x y : ℝ)

theorem comprimentoTotal_eq (L : ℝ) (x y : ℕ) :
    comprimentoTotal L x y = L * (2 * x * y + x + y) := by
  unfold comprimentoTotal N
  push_cast <;> ring

/-- O comprimento é `L` vezes o número de segmentos **contados** em `Contagem`. -/
theorem comprimentoTotal_eq_card (L : ℝ) (x y : ℕ) :
    comprimentoTotal L x y = L * (segmentos x y).card := by
  rw [comprimentoTotal_eq, card_segmentos]
  push_cast <;> ring

/-- Homogeneidade de grau 1: o comprimento tem dimensão de comprimento. -/
theorem comprimentoTotal_homog (k L : ℝ) (x y : ℕ) :
    comprimentoTotal (k * L) x y = k * comprimentoTotal L x y := by
  unfold comprimentoTotal
  ring

theorem N_pos {x y : ℕ} (h : 0 < x + y) : 0 < N x y := by
  unfold N
  generalize 2 * x * y = k
  omega

theorem comprimentoTotal_pos {L : ℝ} {x y : ℕ} (hL : 0 < L) (h : 0 < x + y) :
    0 < comprimentoTotal L x y := by
  unfold comprimentoTotal
  exact mul_pos hL (by exact_mod_cast N_pos h)

/-- Mais peças, mais junta (com `L ≥ 0`). -/
theorem comprimentoTotal_mono {L : ℝ} (hL : 0 ≤ L) {x x' y y' : ℕ}
    (hx : x ≤ x') (hy : y ≤ y') : comprimentoTotal L x y ≤ comprimentoTotal L x' y' := by
  unfold comprimentoTotal N
  apply mul_le_mul_of_nonneg_left _ hL
  exact_mod_cast (show 2 * x * y + x + y ≤ 2 * x' * y' + x' + y' by
    have h2 : 2 * x * y ≤ 2 * x' * y' := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hx) hy
    linarith)

/-! ### Etapa E — Volume de rejunte (modelo do artigo) -/

/-- **Definição do modelo aproximado do artigo:** canais retangulares de
largura `w` e profundidade `p` ao longo de cada segmento. -/
def volume (w p L : ℝ) (x y : ℕ) : ℝ := w * p * comprimentoTotal L x y

theorem volume_eq (w p L : ℝ) (x y : ℕ) :
    volume w p L x y = w * p * L * (2 * x * y + x + y) := by
  unfold volume
  rw [comprimentoTotal_eq]
  ring

theorem volume_pos {w p L : ℝ} {x y : ℕ} (hw : 0 < w) (hp : 0 < p) (hL : 0 < L)
    (h : 0 < x + y) : 0 < volume w p L x y :=
  mul_pos (mul_pos hw hp) (comprimentoTotal_pos hL h)

/-- Homogeneidade de grau 3: o volume tem dimensão de volume. -/
theorem volume_homog (k w p L : ℝ) (x y : ℕ) :
    volume (k * w) (k * p) (k * L) x y = k ^ 3 * volume w p L x y := by
  rw [volume_eq, volume_eq]
  ring

/-! ### Etapa F — Margem de desperdício -/

/-- Volume acrescido da margem `m` (10% é `m = 0.1`). -/
def comMargem (m V : ℝ) : ℝ := V * (1 + m)

/-- Com margem não negativa, nunca se compra menos que o volume calculado. -/
theorem le_comMargem {m V : ℝ} (hV : 0 ≤ V) (hm : 0 ≤ m) : V ≤ comMargem m V := by
  unfold comMargem
  nlinarith [mul_nonneg hV hm]

/-- Para o resultado continuar positivo basta `m > −1`;
"margens" negativas reduzem o volume. -/
theorem comMargem_pos {m V : ℝ} (hV : 0 < V) (hm : -1 < m) : 0 < comMargem m V := by
  unfold comMargem
  exact mul_pos hV (by linarith)

theorem comMargem_lt {m V : ℝ} (hV : 0 < V) (hm : m < 0) : comMargem m V < V := by
  unfold comMargem
  nlinarith

/-- Margens se compõem multiplicativamente: duas de 10% dão 21%, não 20%. -/
theorem comMargem_comMargem (m₁ m₂ V : ℝ) :
    comMargem m₂ (comMargem m₁ V) = comMargem (m₁ + m₂ + m₁ * m₂) V := by
  unfold comMargem
  ring

/-! ### Extensão — modelo geométrico com os cruzamentos -/

/-- **Extensão (não está no artigo).** Área de rejunte num painel de `x × y`
peças de lado `L`, com juntas de largura `w` também em toda a borda:
retângulo total menos a área das peças. -/
def areaRejunte (L w : ℝ) (x y : ℕ) : ℝ :=
  ((x : ℝ) * L + ((x : ℝ) + 1) * w) * ((y : ℝ) * L + ((y : ℝ) + 1) * w)
    - (x : ℝ) * (y : ℝ) * L ^ 2

/-- A área real = área do modelo do artigo + os `(x+1)(y+1)` cruzamentos. -/
theorem areaRejunte_eq (L w : ℝ) (x y : ℕ) :
    areaRejunte L w x y = w * L * (N x y : ℝ) + w ^ 2 * (((x : ℝ) + 1) * ((y : ℝ) + 1)) := by
  unfold areaRejunte N
  push_cast
  ring

/-- Volume de rejunte no modelo geométrico (profundidade constante `p`). -/
def volumeReal (L w p : ℝ) (x y : ℕ) : ℝ := p * areaRejunte L w x y

/-- O modelo do artigo omite exatamente `p·w²·(x+1)(y+1)`. -/
theorem volumeReal_eq (L w p : ℝ) (x y : ℕ) :
    volumeReal L w p x y
      = volume w p L x y + p * w ^ 2 * (((x : ℝ) + 1) * ((y : ℝ) + 1)) := by
  unfold volumeReal
  rw [areaRejunte_eq, volume_eq]
  unfold N
  push_cast
  ring

/-- **O modelo do artigo subestima** (não superestima) o volume. -/
theorem volume_le_volumeReal (L w : ℝ) {p : ℝ} (hp : 0 ≤ p) (x y : ℕ) :
    volume w p L x y ≤ volumeReal L w p x y := by
  rw [volumeReal_eq]
  have : 0 ≤ p * w ^ 2 * (((x : ℝ) + 1) * ((y : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg hp (sq_nonneg w)) (by positivity)
  linarith

theorem volume_lt_volumeReal (L : ℝ) {w p : ℝ} (hw : 0 < w) (hp : 0 < p) (x y : ℕ) :
    volume w p L x y < volumeReal L w p x y := by
  rw [volumeReal_eq]
  have : 0 < p * w ^ 2 * (((x : ℝ) + 1) * ((y : ℝ) + 1)) :=
    mul_pos (mul_pos hp (by positivity)) (by positivity)
  linarith

/-- Variante com juntas medidas de eixo a eixo (comprimento `L + w`). -/
def volumeEixos (w p L : ℝ) (x y : ℕ) : ℝ := w * p * (L + w) * (N x y : ℝ)

/-- Medindo de eixo a eixo, os cruzamentos são contados a mais:
o excesso sobre o volume real é `p·w²·(xy − 1)`. -/
theorem volumeEixos_eq (w p L : ℝ) (x y : ℕ) :
    volumeEixos w p L x y
      = volumeReal L w p x y + p * w ^ 2 * ((x : ℝ) * (y : ℝ) - 1) := by
  unfold volumeEixos
  rw [volumeReal_eq, volume_eq]
  unfold N
  push_cast
  ring

/-! ### Extensão — só juntas internas, com cruzamentos -/

/-- Área de rejunte sem juntas na borda: as `x × y` peças ocupam
`xL + (x−1)w` por `yL + (y−1)w`. -/
def areaRejunteInterno (L w : ℝ) (x y : ℕ) : ℝ :=
  ((x : ℝ) * L + ((x : ℝ) - 1) * w) * ((y : ℝ) * L + ((y : ℝ) - 1) * w)
    - (x : ℝ) * (y : ℝ) * L ^ 2

/-- Para `x, y ≥ 1`: `w·L·(nº de juntas internas) + w²(x−1)(y−1)`. -/
theorem areaRejunteInterno_eq (L w : ℝ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    areaRejunteInterno L w x y
      = w * L * ((segmentosInternos x y).card : ℝ)
        + w ^ 2 * (((x : ℝ) - 1) * ((y : ℝ) - 1)) := by
  unfold areaRejunteInterno
  rw [card_segmentosInternos]
  push_cast [Nat.cast_sub hx, Nat.cast_sub hy]
  ring

end

end FormulaContagem
