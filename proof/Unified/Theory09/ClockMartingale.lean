import Unified.Theory09.ClockFactorPath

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

def clockIncrement (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R : ℕ) (s : ℝ≥0) (ω : Ω) :=
  laplace R (X s ω) - laplace R (X 0 ω) - clockCost a γ X u R ω s

omit m in
theorem clock_zero (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R : ℕ) (ω : Ω) : clockIncrement a γ X u R 0 ω = 0 := by
  simp [clockIncrement,clockCost,heatCost,noiseDrift,spaceTime]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem capped_clock_martingale (S : LocalSolution D γ μ X u) (T : ℝ≥0) (L R n : ℕ) :
    let τ := doubleStop a (clockField γ u R) X T L n
    Martingale (fun t ω => clockIncrement a γ X u R (min (τ ω) t) ω) F P := by
  intro τ
  have hf : Gaussian.IsTest (test R) := test_smooth R
  obtain ⟨I,hi,hτ,hq,he⟩ := stopped_exponential S hf (test_nonneg R) T L n
  let Q := fun t ω => laplace R μ * Laplace.density a (clockField γ u R) I (min (τ ω) t) ω
  have hQ : Martingale Q F P := hq.smul (laplace R μ)
  let B := fun t ω => clockFactor a γ X u R (min (τ ω) t) ω
  have hB : StronglyAdapted F B := clockFactor_adapted S R hτ
  obtain ⟨C,hC,hD⟩ := test_second_bound
  let d := C / ((R:ℝ)+1)^2
  have hd : 0 ≤ d := by unfold d; positivity
  let K := (n:ℝ) + T * (1/2 * d * L : ℝ)
  refine factor_martingale (K := K) hQ hB ?_ ?_
  · funext ω
    simp [clock_zero]
  filter_upwards [rate_path S R,S.paths.cadlag,he] with ω hw hx hw'
  let p := signedRate a γ X u R ω
  have ht : τ ω ≤ massStop (fun s => X s ω) T L := min_le_left ..
  have hc : spent a (clockField γ u R) ω (τ ω) ≤ n :=
    (spent_mono a _ ω (min_le_right ..)).trans (costStop_bound _ _ _ _)
  have hb : (∫ r in Ioc (0:ℝ) (τ ω), |p r|) ≤ K := by
    refine (rate_bound hx hd (hD R)
      (markField_measurable S.paths.predictable γ hf.1.continuous.measurable ω)
      ht hc (hw _).1).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (ht.trans (massStop_le ..))) (by positivity))
  have eq (t : ℝ≥0) : multiplier p (min (τ ω) t : ℝ≥0) * Q t ω =
      laplace R (X (min (τ ω) t) ω) := by
    change _ = Real.exp (-Gaussian.pair (X (min (τ ω) t) ω) (test R))
    have hv : Real.exp (-Gaussian.pair (X (min (τ ω) t) ω) (test R)) =
        Real.exp (-projectionBase μ X τ (test R) t ω +
          area a (clockField γ u R) (min (τ ω) t) ω) *
          Laplace.density a (clockField γ u R) I (min (τ ω) t) ω := hw' t
    rw [hv]
    unfold Q multiplier p
    rw [(hw _).2.1,← mul_assoc]
    congr 1
    change Real.exp _ * Real.exp (-Gaussian.pair μ (test R)) = _
    rw [← Real.exp_add,projectionBase]
    congr 1
    ring
  refine ⟨shortRate (τ ω) p,clock_factor_path hx R (Q := fun t => Q t ω)
    (hw _).1 hb eq,?_,?_⟩
  · intro r
    unfold B clockFactor multiplier
    rw [short_integral]
  · intro t
    have hl (x : ℝ≥0) : multiplier p (min (τ ω) x : ℝ≥0) * Q x ω =
        clockValue X R ω (min (τ ω) x : ℝ≥0) := by
      simpa only [clockValue,Real.toNNReal_coe] using eq x
    have h := (weighted_short (Y := clockValue X R ω) (Q := fun s => Q s ω) hl t).trans
      (hw _).2.2.2
    have h₁ (s) : B s ω * Q s ω = laplace R (X (min (τ ω) s) ω) := eq s
    rw [h,h₁,h₁,min_eq_right (show (0:ℝ≥0) ≤ τ ω from bot_le)]
    rfl

end Unified.Theory09
