import TriHeatGlue
import Unified.ConvJump
import Unified.BridgeRestart
import Actual.Transfer

open MeasureTheory Set Filter ProbabilityTheory SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle.Slab SHEUnified.Group19.Triangle
open Group02.RegDensity ClockRoot
open Unified.Stable Unified.Mild
open scoped NNReal ENNReal Topology Unified.Conv InnerProductSpace BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {T k : ℕ}
    {ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible δ.val γ}
    {I : ℝ≥0 → Test → Ω → ℝ}

/-- Every increment after the deterministic support is zero for the
original compensated integral, including the negative compensator. -/
theorem marked_after_support {g : Ω × Point → ℝ} {M : ℝ≥0 → Ω → ℝ}
    (j : Compensated D g M) (s : ℝ≥0)
    (hs : ∀ z : Ω × Point, s < z.2.1 → g z = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s ≤ t → M t ω = M s ω := by
  have he : (futureSet s (univ : Set Ω)).indicator g = fun z => (0:ℝ) * g z := by
    funext z
    rw [zero_mul]
    by_cases hz : z ∈ futureSet s (univ : Set Ω)
    · rw [indicator_of_mem hz, hs z hz.1]
    · rw [indicator_of_notMem hz]
  have j' := j.after s
  rw [he] at j'
  filter_upwards [j'.unique (j.mul 0)] with ω hh t ht
  have e := hh t
  simpa only [min_eq_left ht,zero_mul,sub_eq_zero] using e

omit m in
/-- Scalar projection of the full-mark Hilbert integrand, pointwise
including zero time, the rational endpoint, and marks outside the strip. -/
theorem marked_ramp_field (b : Paths.Field Ω) {s T : ℝ≥0}
    (hs : s ≤ T) (f : ℝ →ᵇ ℝ) (x : Conv.Space)
    (hx : ∀ (r : ℝ≥0) (y : ℝ), 0 < r → r ≤ T →
      ⟪x,Conv.atom T r y⟫_ℝ = max ((s:ℝ) - (r:ℝ)) 0 * f y) :
    markedSlice (fun ω r y => ⟪x,Conv.integrand T 1 b r ω y⟫_ℝ) 0 T univ =
      timeMarkField 1 b (onTime s (ramp s f)) := by
  funext z
  rcases z with ⟨ω,r,y,w⟩
  by_cases hr : 0 < r
  · by_cases ht : r ≤ T
    · have hmem : (r,y,w) ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T :=
        ⟨trivial,hr,ht⟩
      simp only [markedSlice,indicator_of_mem hmem,Conv.integrand,inner_smul_right,hx r y hr ht,
        timeMarkField,onTime]
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show r ∈ Ioc 0 s from ⟨hr,h⟩),
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
        unfold ramp
        ring
      · rw [indicator_of_notMem (show r ∉ Ioc 0 s from fun hr => h hr.2),
          max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge h)))]
        ring
    · have h : ¬r ≤ s := fun e => ht (e.trans hs)
      simp [markedSlice,timeMarkField,onTime,ht,h]
  · simp [markedSlice,timeMarkField,onTime,hr]

/-- Exact interchange for an arbitrary MarkTests family. The scalar right
side is sampled at s, even when the original Hilbert strip ends later. -/
theorem marked_project (b : Paths.Field Ω) (hp : Paths.PredictableField F.predictable b)
    {s L : ℝ≥0} (hs : s ≤ L)
    (hf : ∀ᵐ ω ∂P, Tail.clock δ.val 0 L (Conv.integrand L 1 b) ω ≠ ∞)
    (j : Tail.Jump Conv.basis D (Conv.integrand L 1 b) 0 L univ N)
    (hi : MarkTests D b I) (f : ℝ →ᵇ ℝ) (x : Conv.Space)
    (hx : ∀ (r : ℝ≥0) (y : ℝ), 0 < r → r ≤ L →
      ⟪x,Conv.atom L r y⟫_ℝ = max ((s:ℝ) - (r:ℝ)) 0 * f y) :
    ∀ᵐ ω ∂P, ⟪x,N L ω⟫_ℝ = I s (onTime s (ramp s f)) ω := by
  have hj := j.scalarize (Conv.integrand_pred hp L 1) MeasurableSet.univ hf x
  rw [marked_ramp_field b hs f x hx] at hj
  have hI := (hi _ (ramp_good s f)).1
  have hz (z : Ω × Point) (h : s < z.2.1) :
      timeMarkField 1 b (onTime s (ramp s f)) z = 0 := by
    simp [timeMarkField,onTime,h.not_ge]
  filter_upwards [hj.unique hI,marked_after_support hI s hz] with ω hw he
  exact (hw L).trans (he L hs)

/-- Same probability space, same N and same second driver. Finite clock
and first moment follow from the actual approximation cap. -/
theorem marked_stage_project (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (hm : MildAt (.marked D) h k T ν u v N)
    (hi : MarkTests D (amp h k u v) I)
    (f : ℝ →ᵇ ℝ) (q : ℚ) (hq : 0 < (q:ℝ)) (hT : (q:ℝ) ≤ T) (x : Conv.Space)
    (hx : ∀ (r : ℝ≥0) (y : ℝ), 0 < r → r ≤ (T:ℝ≥0) →
      ⟪x,Conv.atom T r y⟫_ℝ = max ((q:ℝ) - (r:ℝ)) 0 * f y) :
    Integrable (N T) P ∧ Integrable (rampAt I f q) P ∧
      (∀ᵐ ω ∂P, ⟪x,N T ω⟫_ℝ = rampAt I f q ω) := by
  have hp := pred_amp h k hu hv
  have ha := zero_lt_one.trans h.lower
  have hf : ∀ᵐ ω ∂P, Tail.clock δ.val 0 T (Conv.integrand T 1 (amp h k u v)) ω ≠ ∞ := by
    refine ae_of_all _ fun ω => Conv.integrand_clock hp ha ?_
    rw [mul_one]
    exact ne_top_of_le_ne_top (cap_finite h k T) (cap_clock h hk T u v ω)
  have hbound := (noise_expected ha hp P T).trans_lt
    (ENNReal.mul_ne_top (ClockRoot.radius_fin T) (root_finite (P:=P) h hk T u v)).lt_top
  obtain ⟨hn,_⟩ := driver_center (Conv.integrand_pred hp T 1) hm.stochastic hbound
  have hqt : Real.toNNReal q ≤ (T:ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hT)
  have he : (fun ω => ⟪x,N T ω⟫_ℝ) =ᵐ[P] rampAt I f q := by
    refine marked_project _ hp hqt hf hm.stochastic hi f x ?_
    simpa only [Real.coe_toNNReal _ hq.le] using hx
  exact ⟨hn,(hn.const_inner x).congr he,he⟩

end SHEUnified.TriHeat
end
