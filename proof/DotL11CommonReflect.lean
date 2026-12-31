import DotL11Split
import Unified.Local16.UniformClockRootPaths

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Reflection from reverse time onto the inclusive physical stop. -/
theorem reflect_min {b : ℝ} (hs : s ≤ b) (u : ℝ≥0) (g : ℝ → ℝ) :
    (∫ v in Ioc s b, if clock b v ≤ u then g (b-v) else 0) =
      ∫ v in Ioc (0:ℝ) (min (clock b s) u : ℝ≥0), g v := by
  let A := Ioc (0:ℝ) (min (clock b s) u : ℝ≥0)
  have hm : MeasurableEmbedding (fun v : ℝ => b-v) :=
    (Homeomorph.subLeft b).measurableEmbedding
  rw [← integral_indicator (show MeasurableSet A from measurableSet_Ioc),
    ← ((volume : Measure ℝ).measurePreserving_sub_left b).integral_comp hm (A.indicator g),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hd (x : ℝ) : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hd s,hd b] with v h1 h2
  have hu : b-v ∈ A ↔ v ∈ Ioc s b ∧ clock b v ≤ u := by
    simp only [A,mem_Ioc,clock,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.mpr hs),
      le_min_iff,Real.toNNReal_le_iff_le_coe]
    constructor
    · rintro ⟨hv,hv',hw⟩
      exact ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm h1),by linarith⟩,hw⟩
    rintro ⟨⟨hv,hv'⟩,hw⟩
    exact ⟨sub_pos.mpr (lt_of_le_of_ne hv' h2),by linarith,hw⟩
  simp only [Set.indicator,hu]
  split_ifs <;> grind

omit m in
theorem field_integrable (h : Profiles K e R δ T f q C) (j n : ℕ)
    (hs : s ∈ Icc δ ((T:ℝ)+δ)) {ω : Ω}
    (hi : Integrable (backward a T δ ω) (rect δ ((T:ℝ)+δ))) :
    Integrable (fieldTest (q j) T δ a n ω) (rect s ((T:ℝ)+δ)) := by
  let b := (T:ℝ)+δ
  have hi' : Integrable (backward a T δ ω) (rect s b) :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_left hs.1) le_rfl) le_rfl)
  have hk : MeasurableSet {z : ℝ × ℝ | clock b z.1 ≤ cut a T n ω} :=
    measurableSet_le (by unfold clock; fun_prop) measurable_const
  refine (hi'.norm.mul_const C).mono'
    ((hi'.aestronglyMeasurable.mul (h.heatMeas j).aestronglyMeasurable).indicator hk) ?_
  have ha : ∀ᵐ z ∂rect s b, z.1 ∈ Icc δ b :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv => ⟨hs.1.trans hv.1.le,hv.2⟩)
  filter_upwards [ha] with z hz
  have hq := h.heatBound j z.1 hz z.2
  change ‖fieldTest (q j) T δ a n ω z‖ ≤ ‖backward a T δ ω z‖ * C
  unfold fieldTest
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hq)

def spaceRate (Q : Shape) (b : ℝ) (a : Paths.Field Ω) (ω : Ω) (t : ℝ) : ℝ :=
  ∫ y, (a t.toNNReal ω y : ℝ) * Q (b-t) y

omit m in
theorem field_reflected (h : Profiles K e R δ T f q C) (j n : ℕ)
    (hs : s ∈ Icc δ ((T:ℝ)+δ)) {ω : Ω}
    (hi : Integrable (backward a T δ ω) (rect δ ((T:ℝ)+δ))) :
    fieldIntegral (q j) T δ a n s ω =
      ∫ v in Ioc (0:ℝ) (min (clock ((T:ℝ)+δ) s) (cut a T n ω) : ℝ≥0),
        spaceRate (q j) ((T:ℝ)+δ) a ω v := by
  unfold fieldIntegral
  rw [← reflect_min hs.2 (cut a T n ω) (spaceRate (q j) ((T:ℝ)+δ) a ω)]
  refine (integral_prod _ (field_integrable h j n hs hi)).trans ?_
  apply integral_congr_ae
  filter_upwards with v
  unfold fieldTest backward spaceRate clock
  dsimp only
  split <;> simp

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
