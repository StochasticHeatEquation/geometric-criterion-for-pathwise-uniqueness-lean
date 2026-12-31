import Unified.Local16.WhiteExpTestTime
import Unified.Local16.WhiteExpTestJet

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Theory05.Walsh
open Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ N B D b K L : ℝ} {δ : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {u : Paths.Field Ω} {A f : ℝ → ℝ} {φ ψ : Mild.Family}

def whiteFull (A : ℝ → ℝ) (φ : Mild.Family) (u : Paths.Field Ω) (w : Ω) (z : ℝ × ℝ) :=
  A z.2 * φ z.1 z.2 * (u z.1.toNNReal w z.2 : ℝ)

def whiteHigh (A : ℝ → ℝ) (φ : Mild.Family) (u : Paths.Field Ω) (N : ℝ) (w : Ω)
    (z : ℝ × ℝ) :=
  if N < (u z.1.toNNReal w z.2 : ℝ) then whiteFull A φ u w z else 0

theorem whiteFull_int (paths : Paths.PathData Q F 2 μ X u)
    (ha : Continuous A) (hA : ∀ x, |A x| ≤ K) (h : WeakTime.Smooth δ φ ψ B) :
    ∀ᵐ w ∂Q, Integrable (whiteFull A φ u w) (slab δ) := by
  filter_upwards [Conv.field_integrable paths] with w hw
  have hi := hw δ
  rw [Conv.field,integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn,← Conv.spaceTime_eq] at hi
  have hm : Measurable (fun z : ℝ × ℝ => A z.2 * φ z.1 z.2) :=
    (ha.measurable.comp measurable_snd).mul h.measurable
  refine hi.bdd_mul (c := K*B) hm.aestronglyMeasurable ?_
  have ht : ∀ᵐ z ∂slab δ, z.1 ∈ Ioc (0:ℝ) (δ:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hA _) (h.bound _ (Ioc_subset_Icc_self hz) _).1
    (abs_nonneg _) ((abs_nonneg _).trans (hA z.2))

omit m in
theorem whiteHigh_split (hd : 0 < δ) (A : ℝ → ℝ) (φ : Mild.Family)
    (u : Paths.Field Ω) (N : ℝ) (w : Ω) (z : ℝ × ℝ) :
    whiteHigh A φ u N w z =
      whiteFull A φ u w z - (δ:ℝ) * whiteAdded A u N δ φ w z := by
  have hd' : (δ:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hd).ne'
  by_cases hv : (u z.1.toNNReal w z.2 : ℝ) ≤ N
  · rw [whiteHigh,ite_eq_right hv.not_gt,whiteAdded,ite_eq_left hv,whiteFull]
    field_simp
    ring
  · simp only [whiteHigh,ite_eq_left (not_le.mp hv),whiteAdded,ite_eq_right hv,mul_zero,sub_zero]

omit m in
theorem white_dt_pair {w : Ω}
    (hp : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) δ), ∀ g : ℝ → ℝ,
      pair (X s.toNNReal w) g = ∫ x, g x * (u s.toNNReal w x : ℝ))
    (A f : ℝ → ℝ) :
    (fun s : ℝ => pair (X s.toNNReal w) (whiteDt δ A f s)) =ᵐ[volume.restrict (Ioc (0:ℝ) δ)]
      fun s => -(δ:ℝ)⁻¹ * ∫ x, whiteFull A (whitePhi δ A f) u w (s,x) := by
  filter_upwards [hp] with s hs
  rw [hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold whiteFull whiteDt
  ring

end Unified.Local16
