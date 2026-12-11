import Mathlib

/-!
# Etapa A — A identidade algébrica do artigo

O artigo afirma que

    F = (x² + x) + (y² + y) − (y − x)²  é igual a  N = 2xy + x + y.

## Escolha de tipo

A identidade é verdadeira nos **inteiros** `ℤ` para quaisquer `x` e `y`, e é aí
que ela é provada (`F_eq`).

Nos **naturais** `ℕ` ela é falsa em geral, porque a subtração de `ℕ` é truncada:
`4 - 5 = 0`. Com `x = 5` e `y = 4` (o próprio exemplo do artigo!) a expressão
`(y - x)^2` vale `0` em `ℕ`, e não `1`, e o resultado sai `50` em vez de `49`
(`Fnat_5_4`). Em `ℕ` a identidade vale exatamente quando `x ≤ y`
(`Fnat_eq_iff`). Por isso a forma original só é segura em `ℤ`, ou em `ℕ`
trocando `(y - x)` pela distância `|y - x|`.

## Táticas usadas

* `ring` prova igualdades entre polinômios em anéis comutativos: ela coloca os
  dois lados numa forma normal (soma de monômios ordenados) e compara.
  É exatamente a conta "expandir e cancelar" do artigo, feita por máquina.
* `decide` avalia uma proposição decidível com números concretos.
* `push_cast` empurra a coerção `ℕ → ℤ` para dentro das somas e produtos.
* `nlinarith` procura uma combinação de hipóteses (e de produtos de hipóteses)
  que leve a uma contradição linear.
-/

namespace FormulaContagem

/-- Número de segmentos de uma grade `x × y` na forma simplificada,
Equação (1) do artigo. Definida em `ℕ`, pois conta objetos. -/
def N (x y : ℕ) : ℕ := 2 * x * y + x + y

/-- A forma original do artigo, interpretada nos inteiros. -/
def F (x y : ℤ) : ℤ := (x ^ 2 + x) + (y ^ 2 + y) - (y - x) ^ 2

/-- **Identidade principal (Etapa A).** Vale para quaisquer inteiros. -/
theorem F_eq (x y : ℤ) : F x y = 2 * x * y + x + y := by
  unfold F
  ring

/-- Para entradas naturais, `F` coincide com a contagem `N`. -/
theorem F_natCast (x y : ℕ) : F x y = (N x y : ℤ) := by
  rw [F_eq]
  unfold N
  push_cast <;> ring

/-! ### A mesma expressão em `ℕ`, com subtração truncada -/

/-- A expressão original escrita ingenuamente em `ℕ`. -/
def Fnat (x y : ℕ) : ℕ := (x ^ 2 + x) + (y ^ 2 + y) - (y - x) ^ 2

/-- Em `ℕ`, `4 - 5 = 0`. -/
example : (4 : ℕ) - 5 = 0 := by decide

/-- No exemplo do artigo (`x = 5`, `y = 4`), a versão em `ℕ` dá 50. -/
theorem Fnat_5_4 : Fnat 5 4 = 50 := by decide

/-- ... e portanto difere da contagem correta, 49. -/
theorem Fnat_5_4_ne : Fnat 5 4 ≠ N 5 4 := by decide

/-- Lema auxiliar: com `y = x + k`, a subtração em `ℕ` não trunca. -/
private theorem aux (a k : ℕ) :
    (a ^ 2 + a) + ((a + k) ^ 2 + (a + k)) - k ^ 2 = 2 * a * (a + k) + a + (a + k) := by
  have h : (a ^ 2 + a) + ((a + k) ^ 2 + (a + k))
      = (2 * a * (a + k) + a + (a + k)) + k ^ 2 := by ring
  rw [h, Nat.add_sub_cancel]

/-- Em `ℕ`, a identidade vale quando `x ≤ y`. -/
theorem Fnat_of_le {x y : ℕ} (h : x ≤ y) : Fnat x y = N x y := by
  obtain ⟨k, rfl⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
  unfold Fnat N
  rw [Nat.add_sub_cancel_left]
  exact aux x k

/-- Em `ℕ`, a identidade vale **se e somente se** `x ≤ y`. -/
theorem Fnat_eq_iff (x y : ℕ) : Fnat x y = N x y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    -- Com y < x, a subtração `y - x` vale 0 em ℕ.
    have h0 : y - x = 0 := Nat.sub_eq_zero_of_le hlt.le
    have h1 : x ^ 2 + x + (y ^ 2 + y) = 2 * x * y + x + y := by
      simpa [Fnat, N, h0] using h
    -- Passando para ℤ: x² + y² = 2xy, mas (x − y)² > 0.
    have h2 : (x : ℤ) ^ 2 + x + (y ^ 2 + y) = 2 * x * y + x + y := by exact_mod_cast h1
    have h3 : (y : ℤ) < x := by exact_mod_cast hlt
    nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h3)]
  · exact Fnat_of_le

/-! ### Uma leitura correta da forma original

A Seção 3.1 do artigo interpreta `x² + x` como "palitos horizontais se cada
quadrado fosse independente". Essa leitura não se sustenta: com quadrados
independentes haveria `4xy` palitos. A leitura que o Lean confirma é outra:

* `x² + x` é **metade** dos segmentos de uma grade quadrada `x × x`
  (`NZ_quadrada`);
* `(y − x)²` é exatamente quanto a média das grades quadradas `x × x` e `y × y`
  excede a grade `x × y` (`correcao`).
-/

/-- `N` estendida aos inteiros, só para enunciar as identidades abaixo. -/
def NZ (x y : ℤ) : ℤ := 2 * x * y + x + y

theorem NZ_quadrada (x : ℤ) : NZ x x = 2 * (x ^ 2 + x) := by
  unfold NZ
  ring

theorem correcao (x y : ℤ) : 2 * (y - x) ^ 2 = NZ x x + NZ y y - 2 * NZ x y := by
  unfold NZ
  ring

end FormulaContagem
