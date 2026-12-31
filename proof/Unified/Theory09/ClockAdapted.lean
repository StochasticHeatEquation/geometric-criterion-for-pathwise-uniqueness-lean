import Unified.Theory09.ClockBudget

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}


variable [F.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem stopped_adapted_ae {B : ℝ≥0 → Ω → ℝ}
    (hb : StronglyAdapted F B) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) :
    StronglyAdapted F (fun t ω => B (min (θ ω) t) ω) := by
  classical
  let E := {ω | Continuous (fun t => B t ω)}
  let Z := fun s => E.indicator (B s)
  have had : StronglyAdapted F Z := by
    intro s
    have hm : MeasurableSet[F s] E := by
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) MeasurableSet.univ
      filter_upwards [hc] with ω hω using iff_of_true hω trivial
    exact (hb s).indicator hm
  have hz (ω) : Continuous (fun s => Z s ω) := by
    by_cases hω : ω ∈ E
    · simp only [Z,indicator_of_mem hω]
      exact hω
    · simp only [Z,indicator_of_notMem hω]
      exact continuous_const
  intro t
  refine adapted_limit (P := P) (fun _ => had.stoppedProcess hz hθ t) ?_
  filter_upwards [hc] with ω h
  simp only [stoppedProcess,← WithTop.coe_min,min_comm t (θ ω),Z,
    indicator_of_mem (show ω ∈ E from h)]
  exact tendsto_const_nhds

def clockFactor (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R : ℕ) (t : ℝ≥0) (ω : Ω) := multiplier (signedRate a γ X u R ω) t

variable [F.IsRightContinuous]

theorem clockFactor_adapted (S : LocalSolution D γ μ X u) (R : ℕ)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) :
    StronglyAdapted F (fun t ω => clockFactor a γ X u R (min (θ ω) t) ω) := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  obtain ⟨I,hi,ha,_,_,he⟩ := S.test_version hf
  apply stopped_adapted_ae (P := P) (B := clockFactor a γ X u R) _ _ hθ
  · intro t
    have h : Measurable[F t] (fun ω => Real.exp (area a (clockField γ u R) t ω -
        (Gaussian.pair (X t ω) (test R) - Gaussian.pair μ (test R) - I t ω))) :=
      (area_adapted hi.predictable a t |>.sub
        ((((pair_meas hf).comp (S.paths.adapted t)).sub measurable_const).sub (ha t))).exp
    refine adapted_limit (P := P) (fun _ => h.stronglyMeasurable) ?_
    filter_upwards [rate_path S R,he] with ω hw hx
    have eq : clockFactor a γ X u R t ω = Real.exp (area a (clockField γ u R) t ω -
        (Gaussian.pair (X t ω) (test R) - Gaussian.pair μ (test R) - I t ω)) := by
      rw [clockFactor,multiplier,(hw t).2.1,(hx t).2]
      congr 1
      ring
    rw [eq]
    exact tendsto_const_nhds
  · filter_upwards [rate_path S R] with ω hw
    have hi' (r : ℝ) : IntegrableOn (signedRate a γ X u R ω) (Ioc 0 r) := by
      exact (hw r.toNNReal).1.mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal _))
    exact (clockPrimitive_cont hi').rexp

end Unified.Theory09
