import L38L11Noise
import Unified.Local16.UniformClockRootPaths

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization 2}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State} {f q : ℕ → Shape} {C : ℝ}


variable {s : ℝ}

omit m in
theorem field_integrable (h : Profiles K e R δ T f q C)
    (hs : s ∈ Icc δ ((T:ℝ)+δ)) (n j : ℕ) {ω : Ω}
    (hi : Integrable (backward a T δ ω) (rect δ ((T:ℝ)+δ))) :
    Integrable (fieldTest (q j) T δ a n ω) (rect s ((T:ℝ)+δ)) := by
  let b := (T:ℝ)+δ
  let M := rect s b
  have hi' : Integrable (backward a T δ ω) M :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_left hs.1) le_rfl) le_rfl)
  let B := fun z => ‖backward a T δ ω z‖ * C
  have hB : Integrable B M := hi'.norm.mul_const C
  have ha : ∀ᵐ z ∂M, z.1 ∈ Icc δ b :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv => ⟨hs.1.trans hv.1.le,hv.2⟩)
  have hm (j) : AEStronglyMeasurable (fieldTest (q j) T δ a n ω) M := by
    have hk : MeasurableSet {z : ℝ × ℝ | clock b z.1 ≤ cut a T n ω} :=
      measurableSet_le (by unfold clock; fun_prop) measurable_const
    exact (hi'.aestronglyMeasurable.mul (h.heatMeas j).aestronglyMeasurable).indicator hk
  have hb (j) : ∀ᵐ z ∂M, ‖fieldTest (q j) T δ a n ω z‖ ≤ B z := by
    filter_upwards [ha] with z hz
    have hq := h.heatBound j z.1 hz z.2
    unfold B fieldTest
    split
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hq)
  exact hB.mono' (hm j) (hb j)

omit m in
theorem reverse_field {g : Shape} (n : ℕ) {ω : Ω}
    (hs : s ≤ (T:ℝ)+δ)
    (hi : Integrable (fieldTest g T δ a n ω) (rect s ((T:ℝ)+δ))) :
    fieldIntegral g T δ a n s ω =
      ∫ u in Ioc (0:ℝ) (↑(min (clock ((T:ℝ)+δ) s) (cut a T n ω)) : ℝ),
        ∫ y, (a u.toNNReal ω y:ℝ) * g ((T:ℝ)+δ-u) y := by
  let b := (T:ℝ)+δ
  let c := cut a T n ω
  let d := fun u : ℝ => ∫ y, (a u.toNNReal ω y:ℝ) * g (b-u) y
  let B := (Iic (c:ℝ)).indicator d
  have hinner (v : ℝ) :
      (∫ y, fieldTest g T δ a n ω (v,y)) = B (b-v) := by
    have hclock : clock b v ≤ c ↔ b-v ≤ (c:ℝ) := Real.toNNReal_le_iff_le_coe
    change (∫ y, if clock b v ≤ c then (a (clock b v) ω y:ℝ) * g v y else 0) = _
    by_cases h : clock b v ≤ c
    · simp only [ite_eq_left h,B,indicator_of_mem (show b-v ∈ Iic (c:ℝ) from hclock.mp h)]
      simp only [d,sub_sub_cancel,clock]
    · simp only [ite_eq_right h,B,indicator_of_notMem
        (show b-v ∉ Iic (c:ℝ) from mt hclock.mpr h),integral_zero]
  have hsub : 0 ≤ b-s := sub_nonneg.mpr hs
  have hset : Ioc 0 (b-s) ∩ Iic (c:ℝ) = Ioc (0:ℝ) (↑(min (clock b s) c) : ℝ) := by
    ext v
    simp [mem_Ioc,clock,Real.toNNReal_of_nonneg hsub,le_min_iff,and_assoc]
  unfold fieldIntegral rect
  rw [integral_prod _ hi]
  change (∫ v in Ioc s b, ∫ y, fieldTest g T δ a n ω (v,y)) =
    ∫ u in Ioc (0:ℝ) (↑(min (clock b s) c) : ℝ), d u
  simp_rw [hinner]
  rw [← intervalIntegral.integral_of_le hs,intervalIntegral.integral_comp_sub_left B,
    sub_self,intervalIntegral.integral_of_le hsub]
  exact (setIntegral_indicator measurableSet_Iic).trans (by rw [hset])

theorem heat_rate {φ ψ : Mild.Family} {L u : ℝ}
    (h : Mild.Regular T φ ψ L) (hu : u ∈ Icc (0:ℝ) (T:ℝ))
    (ν : MeasureTheory.FiniteMeasure ℝ) (Q : ℝ → ℝ)
    (hq : ∀ y, Q y = -(ψ u y + (1/2:ℝ) * Mild.spaceDeriv φ u y)) :
    Gaussian.pair ν Q =
      -(1/2 * Gaussian.pair ν (Mild.spaceDeriv φ u) + Gaussian.pair ν (ψ u)) := by
  have hp : Integrable (ψ u) (ν : Measure ℝ) :=
    (integrable_const L).mono' (Mild.section_cont h.dt hu).aestronglyMeasurable
      (ae_of_all _ fun y => (h.bound u hu y).2.1)
  have hl : Integrable (Mild.spaceDeriv φ u) (ν : Measure ℝ) :=
    (integrable_const L).mono' (Mild.section_cont h.lap hu).aestronglyMeasurable
      (ae_of_all _ fun y => (h.bound u hu y).2.2)
  unfold Gaussian.pair
  simp_rw [hq]
  rw [integral_neg,integral_add hp (hl.const_mul _),integral_const_mul,add_comm]

theorem drift (sol : SchemePath (.white W) r.scheme γ μ X a)
    (h : Profiles K e R δ T f q C) (hs : s ∈ Icc δ ((T:ℝ)+δ)) (n j : ℕ)
    {ψ : Mild.Family} {L : ℝ} (hr : Mild.Regular T (rev T δ (f j)) ψ L)
    (hq : ∀ u ∈ Icc (0:ℝ) (T:ℝ), ∀ y, q j ((T:ℝ)+δ-u) y =
        -(ψ u y + (1/2:ℝ) * Mild.spaceDeriv (rev T δ (f j)) u y)) :
    ∀ᵐ ω ∂P, fieldIntegral (q j) T δ a n s ω =
      -(∫ u in Ioc (0:ℝ) (↑(min (clock ((T:ℝ)+δ) s) (cut a T n ω)) : ℝ),
        Mild.rate (fun v => X v ω) (rev T δ (f j)) ψ u) := by
  filter_upwards [reverse_integrable sol T δ,Mild.weak_pair_root (scheme_data sol) T] with ω hi hw
  rw [reverse_field n hs.2 (field_integrable h hs n j hi),← integral_neg]
  apply integral_congr_ae
  let t := min (clock ((T:ℝ)+δ) s) (cut a T n ω)
  have ht : t ≤ T := (min_le_right ..).trans (cut_le a T n ω)
  have hs' : Ioc (0:ℝ) t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset hs' hw] with u hu he
  have hu' : u ∈ Icc (0:ℝ) (T:ℝ) := ⟨hu.1.le,(hs' hu).2⟩
  have hr' := heat_rate hr hu' (X u.toNNReal ω) _ (hq u hu')
  rw [he] at hr'
  exact (integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)).trans hr'

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
