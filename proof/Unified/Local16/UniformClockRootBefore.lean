import Unified.Local16.UniformClockRootNoise
import Unified.Local16.UniformClockRootReads

/- Compare the original integral and its stopped version on every
   rational output window. Endpoint inclusion belongs to the input. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type*} {T : ℝ≥0} {a γ : ℝ} {v u : Paths.Field Ω}
  {m : ℝ≥0∞} {μ : FiniteMeasure ℝ} {J N : ℝ≥0 → Ω → Conv.Space}

theorem read_match :
    Restrict.Match T (hit T a v m) (fun _ => 1) (Conv.integrand T 1 v) (input T a v m) := by
  intro s hs ht ω y
  have h := Restrict.atom_stop T (hit T a v m) (fun t w z => (v t w z : ℝ)) s hs ht ω y
  simpa only [Conv.integrand, Real.rpow_one, input, hs, true_and] using h

theorem weight_one (T : ℝ≥0) : Restrict.BoundedEarly T (fun _ => 1) :=
  fun _ _ _ => ⟨1,zero_le_one,fun _ _ => abs_one.le⟩

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem read_start : Restrict.Start P T (fun _ => 1)
    (fun _ => Conv.init T μ) (fun _ => Conv.init T μ) (U T μ J) J :=
  ae_of_all _ fun _ => ⟨rfl,ae_of_all _ fun _ _ => (one_mul _).symm⟩

theorem pre_of_before (hr : ∀ᵐ ω ∂P, Conv.Represents T μ u J ω)
    (he : ∀ᵐ ω ∂P, Restrict.Before (hit T a v m) (fun _ => 1) (U T μ J) (U T μ N) ω) :
    PreEq P T a v u m (U T μ N) := by
  filter_upwards [hr,he] with ω hw hp
  rw [strip_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae hp,ae_restrict_of_ae hw.2.1] with z hz h₁ h₂
  have ht : z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) :=
    ⟨hz.1.1,hz.1.2.le.trans (NNReal.coe_le_coe.mpr (hit_le ω))⟩
  rw [h₁ hz, one_mul, U, ← h₂, Conv.field, indicator_of_mem ht]

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} {b : HilbertBasis ι ℝ Conv.Space} {d : Driver P F a}

theorem pre_eq (hv : Paths.PredictableField F.predictable v)
    (hf : ∀ᵐ ω ∂P, accrued a v ω T ≠ ∞) (hm : m ≠ ∞)
    (j : d.Integral b T (Conv.integrand T 1 v) J)
    (hr : ∀ᵐ ω ∂P, Conv.Represents T μ u J ω)
    (l : d.Integral Conv.basis T (input T a v m) N) :
    PreEq P T a v u m (U T μ N) := by
  apply pre_of_before hr
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    obtain ⟨_,_,l⟩ := l
    exact Restrict.walsh (hit_stop hv) (ae_of_all _ hit_le) measurable_const
      (weight_one T) read_start read_match j l
  | @marked δ D =>
    have ha := zero_lt_one.trans δ.property.1
    have hf' : ∀ᵐ ω ∂P, Tail.clock δ.val 0 T (Conv.integrand T 1 v) ω ≠ ∞ := by
      filter_upwards [hf] with ω hw
      apply Conv.integrand_clock hv ha
      rw [mul_one]
      exact hw
    exact Restrict.jump (ae_of_all _ hit_le) measurable_const (weight_one T)
      read_start read_match (Conv.integrand_pred hv T 1) hf' (input_pred hv)
      (ae_of_all _ (stopped_energy_finite ha hv hm)) j l

/-- A certificate records the stopped integral itself, the identification,
    and the noncircular order of the estimates. -/
structure Stopped (d : Driver P F a) (T : ℝ≥0) (γ : ℝ) (M : ℝ≥0) (μ : FiniteMeasure ℝ)
    (u v : Paths.Field Ω) (m : ℝ≥0∞) (N : ℝ≥0 → Ω → Conv.Space) : Prop where
  stopping : IsStoppingTime F (fun ω => (hit T a v m ω : WithTop ℝ≥0))
  capped : ∀ ω, hit T a v m ω ≤ T ∧ B T a v m ω ≤ m
  pred : Tail.Pred F (input T a v m)
  integral : d.Integral Conv.basis T (input T a v m) N
  measurable : Measurable (U T μ N)
  agreement : PreEq P T a v u m (U T μ N)
  estimates : Estimate P T a γ μ M (rate T a) v m (U T μ N)

theorem construct {M : ℝ≥0} (h : Admissible a γ) (hm : m ≠ ∞)
    (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞)) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (hg : Growth T P a γ u v)
    (hf : ∀ᵐ ω ∂P, accrued a v ω T ≠ ∞) (hl : MassBudget P T μ u)
    (j : d.Integral b T (Conv.integrand T 1 v) J)
    (hr : ∀ᵐ ω ∂P, Conv.Represents T μ u J ω) :
    ∃ N, Stopped d T γ M μ u v m N := by
  have ha := zero_lt_one.trans h.lower
  have hp := input_pred (T:=T) (m:=m) (a:=a) hv
  obtain ⟨N,l⟩ := realize d hp (ae_of_all _ (stopped_energy_finite ha hv hm))
  have hU := U_meas (adapted l) T μ
  have he := pre_eq hv hf hm j hr l
  exact ⟨N, hit_stop hv, fun ω => ⟨hit_le ω,cap_B ω⟩, hp,l,hU,he,
    estimate h (rate_fin T a) hm hM hu hg hl hU he (linear_bound ha hv l)⟩

end Unified.Local16.ClockRoot
