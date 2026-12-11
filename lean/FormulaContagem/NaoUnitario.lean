import FormulaContagem.Rejunte

/-!
# Revisão da Seção 4.3 do artigo — elementos não unitários

O artigo considera elementos retangulares `a × b` (`a` na horizontal, `b` na
vertical), com `x = X/a` e `y = Y/b`, e escreve

    L_total = a·b·(2·(X/a)·(Y/b) + X/a + Y/b) = 2XY + aY + bX.

## O que o Lean mostra

* A **álgebra** da simplificação está certa (`comprimentoArtigo_eq`).
* A **modelagem** está errada: o fator `a·b` é uma área, e o resultado
  `2XY + aY + bX` tem dimensão de **área**, não de comprimento. Isso aparece
  como homogeneidade de grau 2 (`comprimentoArtigo_homog`), enquanto um
  comprimento tem grau 1 (`comprimentoRetangular_homog`).
* O comprimento correto vem direto da contagem: há `x(y+1)` segmentos
  horizontais de comprimento `a` e `y(x+1)` verticais de comprimento `b`:

      L_total = a·x(y+1) + b·y(x+1) = XY(1/a + 1/b) + X + Y.

* Contraexemplo: um único elemento `2 × 2` tem perímetro 8, mas a fórmula do
  artigo dá 16 (`contraexemplo`).
* Os dois só coincidem em casos especiais, como `a = b = 1`, o que explica por
  que o erro passa despercebido com elementos unitários (`coincidem_unitario`).

Observação: `x = X/a` também supõe que `a` divide `X` e ignora a largura das
juntas. Isso não é formalizado aqui; fica registrado como limitação do modelo.

## Táticas

* `linear_combination` prova uma igualdade somando múltiplos de hipóteses
  (aqui, `a·(1/a) = 1` e `b·(1/b) = 1`, que exigem `a ≠ 0` e `b ≠ 0`) e
  deixando o resto para `ring`.
* `norm_num` avalia as contas numéricas do contraexemplo.
-/

namespace FormulaContagem

noncomputable section

/-- **Comprimento correto** para elementos `a × b`: cada segmento horizontal
contado em `Contagem` mede `a`; cada vertical mede `b`. -/
def comprimentoRetangular (a b : ℝ) (x y : ℕ) : ℝ :=
  a * ((horizontais x y).card : ℝ) + b * ((verticais x y).card : ℝ)

theorem comprimentoRetangular_eq (a b : ℝ) (x y : ℕ) :
    comprimentoRetangular a b x y = (a + b) * x * y + a * x + b * y := by
  unfold comprimentoRetangular
  rw [card_horizontais, card_verticais]
  push_cast
  ring

/-- Em termos das dimensões totais `X = a·x` e `Y = b·y`. -/
theorem comprimentoRetangular_XY {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℕ) :
    comprimentoRetangular a b x y
      = (a * x) * (b * y) * (1 / a + 1 / b) + a * x + b * y := by
  rw [comprimentoRetangular_eq]
  have h1 : a * (1 / a) = 1 := mul_one_div_cancel ha
  have h2 : b * (1 / b) = 1 := mul_one_div_cancel hb
  -- `ring` trata `1 / a` como um átomo; as duas hipóteses dizem que ele é o inverso.
  linear_combination (-(b * x * y)) * h1 - (a * x * y) * h2

/-- Com peças quadradas de lado `L`, recupera o modelo do artigo. -/
theorem comprimentoRetangular_quadrado (L : ℝ) (x y : ℕ) :
    comprimentoRetangular L L x y = comprimentoTotal L x y := by
  rw [comprimentoRetangular_eq, comprimentoTotal_eq]
  ring

/-- O comprimento correto é homogêneo de grau 1. -/
theorem comprimentoRetangular_homog (k a b : ℝ) (x y : ℕ) :
    comprimentoRetangular (k * a) (k * b) x y = k * comprimentoRetangular a b x y := by
  rw [comprimentoRetangular_eq, comprimentoRetangular_eq]
  ring

/-- A expressão da Seção 4.3 do artigo, como está escrita. -/
def comprimentoArtigo (a b X Y : ℝ) : ℝ :=
  a * b * (2 * (X / a) * (Y / b) + X / a + Y / b)

/-- A simplificação algébrica do artigo está correta. -/
theorem comprimentoArtigo_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (X Y : ℝ) :
    comprimentoArtigo a b X Y = 2 * X * Y + b * X + a * Y := by
  unfold comprimentoArtigo
  have h1 : a * (1 / a) = 1 := mul_one_div_cancel ha
  have h2 : b * (1 / b) = 1 := mul_one_div_cancel hb
  linear_combination (2 * X * Y * (b * (1 / b)) + b * X) * h1 + (2 * X * Y + a * Y) * h2

/-- ... mas a expressão é homogênea de grau 2: tem dimensão de área. -/
theorem comprimentoArtigo_homog {k a b : ℝ} (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (X Y : ℝ) :
    comprimentoArtigo (k * a) (k * b) (k * X) (k * Y) = k ^ 2 * comprimentoArtigo a b X Y := by
  rw [comprimentoArtigo_eq (mul_ne_zero hk ha) (mul_ne_zero hk hb), comprimentoArtigo_eq ha hb]
  ring

/-- Um único elemento `2 × 2`: perímetro 8, fórmula do artigo 16. -/
theorem contraexemplo :
    comprimentoRetangular 2 2 1 1 = 8 ∧ comprimentoArtigo 2 2 2 2 = 16 := by
  constructor
  · rw [comprimentoRetangular_eq]
    norm_num
  · rw [comprimentoArtigo_eq (by norm_num) (by norm_num)]
    norm_num

/-- Com elementos unitários (`a = b = 1`, logo `X = x`, `Y = y`)
as duas expressões coincidem. -/
theorem coincidem_unitario (x y : ℕ) :
    comprimentoArtigo 1 1 x y = comprimentoRetangular 1 1 x y := by
  rw [comprimentoArtigo_eq one_ne_zero one_ne_zero, comprimentoRetangular_eq]
  ring

end

end FormulaContagem
