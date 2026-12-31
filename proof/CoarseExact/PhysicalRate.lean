import CoarseExact.FinalLocal
import CoarseExact.SmoothFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1600000
open SHEClosed.Actual (amplitude)
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- The literal original forward-time coarse exponential drift:
Y_t(V_{T+δ-t}) times the linear generator plus the α-power coefficient. -/
def physicalCoarseDrift (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (t : ℝ) (ω : Ω) :=
  let s := (T:ℝ)+δ-t
  Unified.Laplace30.payoff (V K e R s) (X t.toNNReal ω) *
    ∫ y, (a t.toNNReal ω y : ℝ) *
      (deriv (fun q => V K e R q y) s - (1/2:ℝ)*deriv (deriv (V K e R s)) y) +
      (amplitude r.scheme γ a t.toNNReal ω y : ℝ)^α * (V K e R s y)^α

omit m in
theorem physical_coarse_rate_eq (hR : 0 < R) (hd : 0 < δ) (hg : 0 < γ)
    {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) (ω : Ω) :
    stoppedRate r γ K e R δ T X a (fun _ => T) ((T:ℝ)+δ-t) ω =
      physicalCoarseDrift r γ K e R δ T X a t ω := by
  let b := (T:ℝ)+δ
  have hs : 0 < b-t := by dsimp [b]; linarith [ht.2]
  have hle : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  unfold stoppedRate Unified.Laplace30.Coarse.stoppedValue physicalCoarseDrift
  dsimp only
  rw [show (T:ℝ)+δ-((T:ℝ)+δ-t)=t by ring,if_pos hle,min_eq_left hle,
    Real.coe_toNNReal _ ht.1]
  rw [coarse_drift_exact (r:=r) (a:=a) hR hs hg]

/-- The one original local martingale, expressed in forward physical time
with the exact stated drift, not merely an equivalent reverse-time mean. -/
theorem ordinary_physical_identity (hR : 0 < R) (hd : 0 < δ) (hg : 0 < γ)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ordinaryCompensated r γ K e R δ T X a t ω =
      Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ-t)) (X t ω) -
      ∫ u in Ioc 0 (t:ℝ), physicalCoarseDrift r γ K e R δ T X a u ω := by
  let b := (T:ℝ)+δ
  let f := fun v : ℝ => stoppedRate r γ K e R δ T X a (fun _ => T) v ω
  have hf : (∫ v in Ioc (b-t) b, f v) =
      ∫ u in Ioc 0 (t:ℝ), f (b-u) := by
    rw [← intervalIntegral.integral_of_le (sub_le_self b t.coe_nonneg)]
    rw [← intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_comp_sub_left,sub_zero]
  have he : (∫ u in Ioc 0 (t:ℝ), f (b-u)) =
      ∫ u in Ioc 0 (t:ℝ), physicalCoarseDrift r γ K e R δ T X a u ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact physical_coarse_rate_eq hR hd hg ⟨hu.1.le,hu.2.trans (NNReal.coe_le_coe.mpr ht)⟩ ω
  unfold ordinaryCompensated compensatedValue primitive
  rw [min_eq_left ht]
  change _ - (∫ v in Ioc (b-t) b, f v) = _
  have hv : Unified.Laplace30.Coarse.stoppedValue K e R δ T X (fun _ => T) (b-t) ω =
      Unified.Laplace30.payoff (V K e R (b-t)) (X t ω) := by
    unfold Unified.Laplace30.Coarse.stoppedValue
    change Unified.Laplace30.payoff (V K e R (b-min (b-(b-(t:ℝ))).toNNReal T))
      (X (min (b-(b-(t:ℝ))).toNNReal T) ω) = _
    rw [show b-(b-(t:ℝ))=t by ring, Real.toNNReal_coe,min_eq_left ht]
  rw [hf,he,hv]

/-- Full arbitrary-time original statement, with the remaining two actual
ordinary moving-test branch inputs isolated at precisely their existing
R10 type. The smooth family is constructed, not assumed. -/
theorem coarse_exponential_from_branches (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : Branch.{u} ok r T (α=2)) (hj : Branch.{u} ok r T (α<2)) :
    (∀ ω, Monotone (fun n : ℕ => cut a T n ω)) ∧
    (∀ n, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, cut a T n ω = T) ∧
    (∀ n, Martingale (fun (t : ℝ≥0) ω =>
      ordinaryCompensated r γ K e R δ T X a (min t (cut a T n ω)) ω) F P) ∧
    (∀ᵐ ω ∂P, IntegrableOn
      (fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω) (Ioc δ ((T:ℝ)+δ))) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ ω,
      ordinaryCompensated r γ K e R δ T X a t ω =
      Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ-t)) (X t ω) -
      ∫ u in Ioc 0 (t:ℝ), physicalCoarseDrift r γ K e R δ T X a u ω) := by
  have h := test_of_parts ok (smooth_input_all T) hw hj
  have hh := h Ω P F D μ X a sol K e R δ hk he hR hd hd'
  obtain ⟨hmono,hstop,hex,hm,hi⟩ := ordinary_local_semimartingale ok sol hk he hR hd hh
  exact ⟨hmono,hstop,hex,hm,hi,fun _ ht ω => ordinary_physical_identity hR hd ok.pos ht ω⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.physical_coarse_rate_eq
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_physical_identity
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_exponential_from_branches
