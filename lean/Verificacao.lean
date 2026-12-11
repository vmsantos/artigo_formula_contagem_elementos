import FormulaContagem

/-!
Lista os axiomas de que cada resultado principal depende.
O esperado é só `propext`, `Classical.choice` e `Quot.sound`,
os axiomas padrão do Lean/Mathlib. Se aparecer `sorryAx`,
alguma prova está incompleta.

Rode com: `lake env lean Verificacao.lean`
-/

open FormulaContagem

#print axioms F_eq
#print axioms Fnat_eq_iff
#print axioms correcao
#print axioms card_segmentos
#print axioms F_eq_card
#print axioms card_segmentosInternos
#print axioms total_eq_internos_add_perimetro
#print axioms volume_eq
#print axioms volume_homog
#print axioms le_comMargem
#print axioms volumeReal_eq
#print axioms volume_le_volumeReal
#print axioms volumeEixos_eq
#print axioms areaRejunteInterno_eq
#print axioms comprimentoArtigo_homog
#print axioms contraexemplo
#print axioms ex_segmentos_5_4
#print axioms ex_margem
#print axioms ex_volumeReal
