import DotL11CommonReflect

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

def reverseTest (T : ℝ≥0) (δ : ℝ) (p : Shape) : Mild.Family :=
  fun t => p ((T:ℝ)+δ-t)

def reversedGenerator (T : ℝ≥0) (δ : ℝ) (Q : Shape) (φ ψ : Mild.Family) : Prop :=
  ∀ v ∈ Icc (0:ℝ) (T:ℝ), ∀ y, Q ((T:ℝ)+δ-v) y =
    -(ψ v y + (1/2:ℝ) * Mild.spaceDeriv φ v y)

theorem rate_eq_neg {Q : Shape} (h : Mild.Regular T φ ψ C)
    (hg : reversedGenerator T δ Q φ ψ) {Y : Clock.Trajectory}
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) (T:ℝ)) :
    Mild.rate Y φ ψ v = -pair (Y v.toNNReal) (Q ((T:ℝ)+δ-v)) := by
  have hi : Integrable (ψ v) (Y v.toNNReal : Measure ℝ) :=
    (integrable_const C).mono' (Mild.section_cont h.dt hv).aestronglyMeasurable
      (ae_of_all _ (fun x => (h.bound _ hv x).2.1))
  have hj : Integrable (Mild.spaceDeriv φ v) (Y v.toNNReal : Measure ℝ) :=
    (integrable_const C).mono' (Mild.section_cont h.lap hv).aestronglyMeasurable
      (ae_of_all _ (fun x => (h.bound _ hv x).2.2))
  have he : Q ((T:ℝ)+δ-v) = fun y => -(ψ v y + (1/2:ℝ) * Mild.spaceDeriv φ v y) :=
    funext (hg v hv)
  unfold Mild.rate pair
  rw [he,integral_neg,neg_neg,integral_add hi (hj.const_mul _),integral_const_mul,add_comm]

theorem physical_drift (sol : SchemePath D r.scheme γ μ X a)
    (h : Profiles K e R δ T f q C) (j : ℕ) {L : ℝ} (hr : Mild.Regular T φ ψ L)
    (hg : reversedGenerator T δ (q j) φ ψ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s ∈ Icc δ ((T:ℝ)+δ),
      (∫ v in Ioc (0:ℝ) (min (clock ((T:ℝ)+δ) s) (cut a T n ω) : ℝ≥0),
        Mild.rate (fun z => X z ω) φ ψ v) = -fieldIntegral (q j) T δ a n s ω := by
  filter_upwards [Mild.weak_pair_root (scheme_data sol) T,reverse_integrable sol T δ]
    with ω hw hi n s hs
  rw [field_reflected h j n hs hi,← integral_neg]
  let u := min (clock ((T:ℝ)+δ) s) (cut a T n ω)
  have hu : u ≤ T := (min_le_right ..).trans (cut_le a T n ω)
  have hu' : Ioc (0:ℝ) u ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hu)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hu' hw,ae_restrict_mem measurableSet_Ioc]
    with v hv hv'
  rw [rate_eq_neg hr hg (Ioc_subset_Icc_self (hu' hv')),hv]
  unfold spaceRate
  simp only [mul_comm]

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
