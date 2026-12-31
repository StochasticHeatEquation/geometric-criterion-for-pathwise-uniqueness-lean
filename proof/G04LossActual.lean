import G04LossSound
import L06YoungReal

noncomputable section
namespace L18Link19.Direct.CatalogLoss

theorem young_sound : YoungSound := by
  intro i j t a T ht ha
  exact L06Young.catalog_young_mem ht ha

theorem loss_sound : LossSound := loss_sound_from_young young_sound

theorem finite_one_actual {l u : ℕ} {t a : Joint104.Literal.Fixed.I} {T : ℝ}
    (ht : Mem t T) (ha : Joint104.Power.loss 1 l u t = some (some a)) :
    0 < T ∧ L29Rows.finite T ((l:ℝ)/1000) ((u:ℝ)/1000) ∧
    Mem a (L29Rows.cost T ((l:ℝ)/1000) ((u:ℝ)/1000)) :=
  finite_one loss_sound ht ha

#print axioms young_sound
#print axioms loss_sound
#print axioms finite_one_actual
end L18Link19.Direct.CatalogLoss
end
