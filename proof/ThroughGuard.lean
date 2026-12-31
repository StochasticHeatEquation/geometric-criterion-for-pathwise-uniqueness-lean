import PrefixGrowth

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


/-- This uses order only on the original [0,2] via Likelihood. -/
theorem Likelihood.through_two (h : Likelihood P F X Y d) :
    ∀ᵐ w ∂massLaw P X Y d, ∀ t : ℝ≥0, t ≤ 2 → 0 < Local16.massDifference X Y w t := by
  have := h.prob
  let E := {w | ¬∀ t : ℝ≥0, t ≤ 2 → 0 < Local16.massDifference X Y w t}
  have h₀ : (massLaw P X Y d).real E ≤ 0 := by
    by_contra! he
    let r := (massLaw P X Y d).real E / 2
    have hr : 0 < r := half_pos he
    have bad : (massLaw P X Y d).real E ≤ r := by
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        (h.dip le_rfl (by norm_num) hr.le)
      filter_upwards [h.grid_positive 0] with w hw hw'
      change ¬∀ t : ℝ≥0, t ≤ 2 → 0 < Local16.massDifference X Y w t at hw'
      push Not at hw'
      obtain ⟨t,ht,ht'⟩ := hw'
      refine ⟨(t:ℝ),⟨t.coe_nonneg,by exact_mod_cast ht⟩,?_⟩
      rw [hw.1,size,Real.toNNReal_coe]
      exact ht'.trans_lt (mul_pos hr h.pos)
    exact (not_lt.mpr bad) (half_lt_self he)
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h₀ measureReal_nonneg) |>.resolve_right
    (measure_ne_top _ E)

def momentAt (X Y : Paths.Process Ω) (J : ℕ) (test : ℝ → ℝ≥0∞) (i : ℕ) (w : Ω) :=
  (Local16.normalized X Y (meshTime J i) test w).toReal / (meshScale i : ℝ)

def heightAt (Y : Paths.Process Ω) (J : ℕ) (k : ℝ) (i : ℕ) (w : Ω) :=
  (meshScale i : ℝ)^(-k) *
    (∫⁻ y, ENNReal.ofReal (heatKernel (32 * (meshScale i : ℝ)) (-y))
      ∂(Y (meshTime J i) w : Measure ℝ)).toReal

theorem momentAt_nn (X Y : Paths.Process Ω) (J : ℕ) (test : ℝ → ℝ≥0∞) (i : ℕ) (w : Ω) :
    0 ≤ momentAt X Y J test i w :=
  div_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)

theorem heightAt_nn (Y : Paths.Process Ω) (J : ℕ) (k : ℝ) (i : ℕ) (w : Ω) :
    0 ≤ heightAt Y J k i w := by
  unfold heightAt
  positivity

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.through_two
#print axioms SHEUnified.DC30.Likelihood.through_two
#check SHEUnified.DC30.momentAt_nn
#print axioms SHEUnified.DC30.momentAt_nn
#check SHEUnified.DC30.heightAt_nn
#print axioms SHEUnified.DC30.heightAt_nn
