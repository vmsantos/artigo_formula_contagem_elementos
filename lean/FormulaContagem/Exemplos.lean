import FormulaContagem.NaoUnitario

/-!
# Etapa G — Exemplos numéricos do artigo, verificados

Todos os valores são **exatos**: em `ℝ`, `0.3` é o racional `3/10`, e `norm_num`
faz as contas com frações, sem ponto flutuante. Nenhum arredondamento é feito
antes do fim. O único valor aproximado do artigo (`≈ 5,87`) aparece separado,
junto com a prova de que ele é um arredondamento de `5.874`.

## Táticas

* `simp [card_segmentos]` reescreve a cardinalidade pela fórmula e avalia
  a conta com números naturais.
* `norm_num` avalia expressões numéricas em `ℝ` (incluindo decimais).
-/

namespace FormulaContagem

noncomputable section

/-! ### Grade de palitos `5 × 4` (Seção 2) -/

theorem ex_horizontais_5_4 : (horizontais 5 4).card = 25 := by simp [card_horizontais]

theorem ex_verticais_5_4 : (verticais 5 4).card = 24 := by simp [card_verticais]

theorem ex_segmentos_5_4 : (segmentos 5 4).card = 49 := by simp [card_segmentos]

theorem ex_F_5_4 : F 5 4 = 49 := by norm_num [F]

/-! ### Rejunte, parede `10 × 8`, peças de 0,3 m, junta 1 cm × 1 cm (Seção 4.1) -/

theorem ex_segmentos_10_8 : (segmentos 10 8).card = 178 := by simp [card_segmentos]

/-- 53,4 m de junta. -/
theorem ex_comprimento : comprimentoTotal 0.3 10 8 = 53.4 := by
  rw [comprimentoTotal_eq]
  norm_num

/-- 0,00534 m³ de rejunte, pelo modelo do artigo. -/
theorem ex_volume : volume 0.01 0.01 0.3 10 8 = 0.00534 := by
  rw [volume_eq]
  norm_num

/-- Conversão de m³ para litros. -/
def litros (V : ℝ) : ℝ := 1000 * V

theorem ex_litros : litros (volume 0.01 0.01 0.3 10 8) = 5.34 := by
  rw [ex_volume]
  unfold litros
  norm_num

/-- Com 10% de margem: exatamente 5,874 L. -/
theorem ex_margem : comMargem 0.1 (litros (volume 0.01 0.01 0.3 10 8)) = 5.874 := by
  rw [ex_litros]
  unfold comMargem
  norm_num

/-- O "≈ 5,87" do artigo é o arredondamento de 5,874 para duas casas:
não é igual, mas a diferença é menor que meio centésimo. -/
theorem ex_arredondamento : (5.874 : ℝ) ≠ 5.87 ∧ |(5.874 : ℝ) - 5.87| < 0.005 := by
  constructor
  · norm_num
  · rw [abs_sub_lt_iff]
    constructor <;> norm_num

/-! ### O mesmo exemplo no modelo geométrico com cruzamentos -/

/-- Volume real: 0,005439 m³ (5,439 L), contra 0,00534 m³ do artigo. -/
theorem ex_volumeReal : volumeReal 0.3 0.01 0.01 10 8 = 0.005439 := by
  rw [volumeReal_eq, ex_volume]
  norm_num

/-- O artigo subestima em cerca de 1,8% (entre 1,8% e 1,9%). -/
theorem ex_erro_relativo :
    0.018 < (volumeReal 0.3 0.01 0.01 10 8 - volume 0.01 0.01 0.3 10 8)
      / volumeReal 0.3 0.01 0.01 10 8 ∧
    (volumeReal 0.3 0.01 0.01 10 8 - volume 0.01 0.01 0.3 10 8)
      / volumeReal 0.3 0.01 0.01 10 8 < 0.019 := by
  rw [ex_volumeReal, ex_volume]
  constructor <;> norm_num

/-- A margem de 10% cobre essa diferença neste exemplo. -/
theorem ex_margem_cobre :
    volumeReal 0.3 0.01 0.01 10 8 ≤ comMargem 0.1 (volume 0.01 0.01 0.3 10 8) := by
  rw [ex_volumeReal, ex_volume]
  unfold comMargem
  norm_num

/-- Medindo as juntas de eixo a eixo (0,31 m), o resultado seria 0,005518 m³. -/
theorem ex_volumeEixos : volumeEixos 0.01 0.01 0.3 10 8 = 0.005518 := by
  unfold volumeEixos N
  norm_num

/-! ### Só juntas internas -/

/-- Sem as juntas da borda: 142 segmentos (36 a menos). -/
theorem ex_internos_10_8 : (segmentosInternos 10 8).card = 142 := by
  simp [card_segmentosInternos]

/-- Volume só das juntas internas, no modelo do artigo: 0,00426 m³ (4,26 L). -/
theorem ex_volume_internos :
    (0.01 : ℝ) * 0.01 * 0.3 * ((segmentosInternos 10 8).card : ℝ) = 0.00426 := by
  rw [ex_internos_10_8]
  norm_num

/-! ### Treliça (Seção 4.2): 356 m de barras -/

theorem ex_trelica : comprimentoTotal 2 10 8 = 356 := by
  rw [comprimentoTotal_eq]
  norm_num

end

end FormulaContagem
