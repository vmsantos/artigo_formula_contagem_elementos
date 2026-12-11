import FormulaContagem.Identidade

/-!
# Etapas B e C — Contagem combinatória dos segmentos

Aqui a contagem não é uma fórmula postulada: os segmentos são **definidos**
como objetos (pares de vértices da grade) e o Lean **conta** esses objetos.

## Modelo

* Um vértice é um par `(i, j)` com `0 ≤ i ≤ x` e `0 ≤ j ≤ y`.
* Um segmento horizontal liga `(i, j)` a `(i + 1, j)`.
* Um segmento vertical liga `(i, j)` a `(i, j + 1)`.
* Os dois extremos precisam ser vértices da grade.

Nada mais é assumido. As fórmulas `x(y+1)`, `y(x+1)` e `2xy + x + y` são
**teoremas** sobre esses conjuntos.

## Juntas internas (Etapa C)

Um segmento é *interno* quando seu ponto médio está no interior aberto do
retângulo `(0, x) × (0, y)`, isto é, quando ele não está na borda. Para evitar
frações, usamos o dobro do ponto médio: `(i₁ + i₂, j₁ + j₂)`.

## Domínio

As definições aceitam `x = 0` ou `y = 0` (grades degeneradas). Por exemplo,
`segmentos 0 3` é uma linha vertical com 3 segmentos. Isso é útil para mostrar
onde as fórmulas deixam de ter sentido físico (`perimetro_falha_degenerada`).

## Táticas usadas

* `simp [defs]` desdobra as definições e transforma "pertencer a um filtro de
  um produto de intervalos" numa conjunção de desigualdades.
* `omega` decide aritmética linear em `ℕ`/`ℤ` (com `∧`, `∨`, `¬`), inclusive
  subtração truncada. Ela fecha as desigualdades que sobram.
* `Finset.card_nbij'` prova que dois conjuntos finitos têm o mesmo tamanho
  exibindo funções inversas uma da outra entre eles.
* `tauto` fecha tautologias proposicionais.
-/

namespace FormulaContagem

/-- Um ponto da grade, `(coluna, linha)`. -/
abbrev Ponto := ℕ × ℕ

/-- Um segmento, dado pelos seus dois extremos. -/
abbrev Segmento := Ponto × Ponto

/-- Os vértices da grade `x × y`: `(i, j)` com `i ≤ x` e `j ≤ y`. -/
def vertices (x y : ℕ) : Finset Ponto :=
  Finset.range (x + 1) ×ˢ Finset.range (y + 1)

/-- Segmentos horizontais: pares de vértices `(i, j) — (i + 1, j)`. -/
def horizontais (x y : ℕ) : Finset Segmento :=
  (vertices x y ×ˢ vertices x y).filter (fun s => s.2 = (s.1.1 + 1, s.1.2))

/-- Segmentos verticais: pares de vértices `(i, j) — (i, j + 1)`. -/
def verticais (x y : ℕ) : Finset Segmento :=
  (vertices x y ×ˢ vertices x y).filter (fun s => s.2 = (s.1.1, s.1.2 + 1))

/-- Todos os segmentos unitários da grade. -/
def segmentos (x y : ℕ) : Finset Segmento :=
  (vertices x y ×ˢ vertices x y).filter
    (fun s => s.2 = (s.1.1 + 1, s.1.2) ∨ s.2 = (s.1.1, s.1.2 + 1))

/-- Cardinalidade da união de conjuntos disjuntos. -/
theorem card_union_disj {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := by
  have := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty, Nat.add_zero] at this
  exact this

/-! ### Etapa B -/

/-- Há `x(y + 1)` segmentos horizontais: cada um é determinado pelo seu
extremo esquerdo `(i, j)`, com `i < x` e `j ≤ y`. -/
theorem card_horizontais (x y : ℕ) : (horizontais x y).card = x * (y + 1) := by
  have h : (horizontais x y).card = (Finset.range x ×ˢ Finset.range (y + 1)).card := by
    apply Finset.card_nbij' (fun s => s.1) (fun c => (c, (c.1 + 1, c.2)))
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [horizontais, vertices] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ hc
      simp [horizontais, vertices] at hc ⊢ <;> omega
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [horizontais, vertices] at hs ⊢ <;> omega
    · intro c _
      rfl
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range]

/-- Há `y(x + 1)` segmentos verticais: cada um é determinado pelo seu
extremo inferior `(i, j)`, com `i ≤ x` e `j < y`. -/
theorem card_verticais (x y : ℕ) : (verticais x y).card = y * (x + 1) := by
  have h : (verticais x y).card = (Finset.range (x + 1) ×ˢ Finset.range y).card := by
    apply Finset.card_nbij' (fun s => s.1) (fun c => (c, (c.1, c.2 + 1)))
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [verticais, vertices] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ hc
      simp [verticais, vertices] at hc ⊢ <;> omega
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [verticais, vertices] at hs ⊢ <;> omega
    · intro c _
      rfl
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

/-- Todo segmento é horizontal ou vertical. -/
theorem segmentos_eq_union (x y : ℕ) :
    segmentos x y = horizontais x y ∪ verticais x y := by
  ext s
  simp only [segmentos, horizontais, verticais, Finset.mem_filter, Finset.mem_union]
  tauto

/-- Nenhum segmento é horizontal e vertical ao mesmo tempo. -/
theorem horizontais_disjoint_verticais (x y : ℕ) :
    Disjoint (horizontais x y) (verticais x y) := by
  rw [Finset.disjoint_left]
  rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ h1 h2
  simp [horizontais, verticais, vertices] at h1 h2 <;> omega

/-- **Contagem total (Etapa B).** A grade `x × y` tem `2xy + x + y` segmentos. -/
theorem card_segmentos (x y : ℕ) : (segmentos x y).card = 2 * x * y + x + y := by
  rw [segmentos_eq_union, card_union_disj (horizontais_disjoint_verticais x y),
    card_horizontais, card_verticais]
  ring

/-- A contagem direta coincide com a forma original do artigo (em `ℤ`). -/
theorem F_eq_card (x y : ℕ) : F x y = (segmentos x y).card := by
  rw [F_eq, card_segmentos]
  push_cast <;> ring

/-! ### Etapa C — só as juntas internas -/

/-- O ponto médio do segmento está no interior aberto do retângulo.
(Usamos o dobro das coordenadas para não precisar de frações.) -/
def meioNoInterior (x y : ℕ) (s : Segmento) : Prop :=
  0 < s.1.1 + s.2.1 ∧ s.1.1 + s.2.1 < 2 * x ∧ 0 < s.1.2 + s.2.2 ∧ s.1.2 + s.2.2 < 2 * y

instance (x y : ℕ) : DecidablePred (meioNoInterior x y) := fun s => by
  unfold meioNoInterior
  infer_instance

def horizontaisInternos (x y : ℕ) : Finset Segmento :=
  (horizontais x y).filter (meioNoInterior x y)

def verticaisInternos (x y : ℕ) : Finset Segmento :=
  (verticais x y).filter (meioNoInterior x y)

/-- Segmentos internos: os que não estão na borda do retângulo. -/
def segmentosInternos (x y : ℕ) : Finset Segmento :=
  (segmentos x y).filter (meioNoInterior x y)

/-- Um horizontal interno fica numa linha `j` com `0 < j < y`:
há `x(y − 1)` deles. -/
theorem card_horizontaisInternos (x y : ℕ) :
    (horizontaisInternos x y).card = x * (y - 1) := by
  have h : (horizontaisInternos x y).card
      = (Finset.range x ×ˢ Finset.range (y - 1)).card := by
    apply Finset.card_nbij' (fun s => (s.1.1, s.1.2 - 1))
      (fun c => ((c.1, c.2 + 1), (c.1 + 1, c.2 + 1)))
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [horizontaisInternos, horizontais, vertices, meioNoInterior] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ hc
      simp [horizontaisInternos, horizontais, vertices, meioNoInterior] at hc ⊢ <;> omega
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [horizontaisInternos, horizontais, vertices, meioNoInterior] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ _
      simp
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range]

/-- Um vertical interno fica numa coluna `i` com `0 < i < x`:
há `y(x − 1)` deles. -/
theorem card_verticaisInternos (x y : ℕ) :
    (verticaisInternos x y).card = y * (x - 1) := by
  have h : (verticaisInternos x y).card
      = (Finset.range (x - 1) ×ˢ Finset.range y).card := by
    apply Finset.card_nbij' (fun s => (s.1.1 - 1, s.1.2))
      (fun c => ((c.1 + 1, c.2), (c.1 + 1, c.2 + 1)))
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [verticaisInternos, verticais, vertices, meioNoInterior] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ hc
      simp [verticaisInternos, verticais, vertices, meioNoInterior] at hc ⊢ <;> omega
    · rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ hs
      simp [verticaisInternos, verticais, vertices, meioNoInterior] at hs ⊢ <;> omega
    · rintro ⟨p, q⟩ _
      simp
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

theorem segmentosInternos_eq_union (x y : ℕ) :
    segmentosInternos x y = horizontaisInternos x y ∪ verticaisInternos x y := by
  ext s
  simp only [segmentosInternos, horizontaisInternos, verticaisInternos,
    segmentos_eq_union, Finset.mem_filter, Finset.mem_union]
  tauto

theorem internos_disjoint (x y : ℕ) :
    Disjoint (horizontaisInternos x y) (verticaisInternos x y) := by
  rw [Finset.disjoint_left]
  rintro ⟨⟨p, q⟩, ⟨r, t⟩⟩ h1 h2
  simp [horizontaisInternos, verticaisInternos, horizontais, verticais, vertices,
    meioNoInterior] at h1 h2 <;> omega

/-- **Contagem das juntas internas (Etapa C).** -/
theorem card_segmentosInternos (x y : ℕ) :
    (segmentosInternos x y).card = x * (y - 1) + y * (x - 1) := by
  rw [segmentosInternos_eq_union, card_union_disj (internos_disjoint x y),
    card_horizontaisInternos, card_verticaisInternos]

/-- Em `ℕ`, `x(y − 1) + y(x − 1) = 2xy − x − y` vale **sempre**, mas por
coincidência: quando `x = 0` ou `y = 0` os dois lados são truncados para 0. -/
theorem internos_nat (x y : ℕ) : x * (y - 1) + y * (x - 1) = 2 * x * y - x - y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  have h : 2 * (a + 1) * (b + 1) = ((a + 1) * b + (b + 1) * a) + (b + 1) + (a + 1) := by
    ring
  rw [h]
  simp only [Nat.add_sub_cancel]

/-- Em `ℤ`, a contagem das internas é `2xy − x − y` quando `x, y ≥ 1`. -/
theorem card_segmentosInternos_int {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ((segmentosInternos x y).card : ℤ) = 2 * x * y - x - y := by
  rw [card_segmentosInternos]
  push_cast [Nat.cast_sub hx, Nat.cast_sub hy]
  ring

/-- Sem a hipótese `x ≥ 1`, a fórmula em `ℤ` dá um número negativo:
com `x = 0`, `y = 3` não há juntas internas, mas `2xy − x − y = −3`. -/
theorem internos_int_falha :
    (segmentosInternos 0 3).card = 0 ∧ (2 * 0 * 3 - 0 - 3 : ℤ) = -3 := by
  constructor
  · simp [card_segmentosInternos]
  · norm_num

/-- Total = internas + perímetro, para revestimentos de verdade (`x, y ≥ 1`):
a borda tem `2(x + y)` segmentos. -/
theorem total_eq_internos_add_perimetro {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (segmentos x y).card = (segmentosInternos x y).card + 2 * (x + y) := by
  rw [card_segmentos, card_segmentosInternos]
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- Numa grade degenerada (`x = 0`, uma só linha vertical de 3 segmentos)
a relação acima falha: 3 ≠ 0 + 6. -/
theorem perimetro_falha_degenerada :
    (segmentos 0 3).card ≠ (segmentosInternos 0 3).card + 2 * (0 + 3) := by
  simp [card_segmentos, card_segmentosInternos]

end FormulaContagem
