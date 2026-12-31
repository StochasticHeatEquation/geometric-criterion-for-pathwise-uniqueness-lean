import Unified.Local17.ZoomStart
import Actual.EndpointNoise

/-! Compare the terminal heat traces on the same sample space. The kernel
at zero lag is zero in SheTheorem. The terminal value uses the continuous
Walsh version and is not obtained by substituting lag zero into the heat semigroup. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open SHEClosed.Actual
open TopologicalSpace
variable {γ : ℝ} {S : ℝ≥0} {u : Paths.Field Ω}

omit m in
theorem probe_change (hT : 0 < T) (hg : γ < 1) {r : ℝ} (hs : (S:ℝ) ≤ r) (x y : ℝ)
    (u : Paths.Field Ω) (t : ℝ≥0) (w : Ω) (z : ℝ) :
    let k := powerIndex 2 γ
    factor T * SHEClosed.Actual.probe (field T k x u) γ r y S t w z =
      (T:ℝ)^(-k) * SHEClosed.Actual.probe u γ ((T:ℝ)*r) (x+Real.sqrt T*y) (T*S)
        (T*t) w (x+Real.sqrt T*z) := by
  rcases hs.lt_or_eq with h|rfl
  · exact heat_integrand hT hg h x y u t w z
  by_cases h : t < S
  · have a := heat_integrand hT hg (NNReal.coe_lt_coe.mpr h) x y u t w z
    simpa only [SHEClosed.Actual.probe,Gaussian.integrand,Mild.onTime,indicator,mem_Ioc,
      mul_le_mul_iff_right₀ hT,h.le,le_refl,and_true] using a
  have h0 : ¬0 < (S:ℝ)-t := not_lt.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_gt h)))
  have h1 : ¬0 < (T:ℝ)*S-(T:ℝ)*t := by
    rw [← mul_sub,mul_pos_iff_of_pos_left (NNReal.coe_pos.mpr hT)]
    exact h0
  simp [SHEClosed.Actual.probe,Gaussian.integrand,Mild.onTime,indicator,MildKernel.φ,heatKernel,h0,h1]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {ν : FM} {X : Paths.Process Ω}

theorem probe_walsh (W : WhiteNoise P F) (hT : 0 < T) (hg : γ < 1)
    {r : ℝ} (hs : (S:ℝ) ≤ r) (x y : ℝ) (u : Paths.Field Ω) :
    let k := powerIndex 2 γ
    let H := SHEClosed.Actual.probe u γ ((T:ℝ)*r) (x+Real.sqrt T*y) (T*S)
    let G := SHEClosed.Actual.probe (field T k x u) γ r y S
    ∀ (p : PredictableField F H) (l : LocallySquareIntegrable P H)
      (q : PredictableField (changed F hT) G) (j : LocallySquareIntegrable P G),
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, localIntegral (noise W hT x) q j t w =
        (T:ℝ)^(-k) * localIntegral W p l (T*t) w := by
  intro k H G p l q j
  have hf : factor T ≠ 0 := by unfold factor; positivity
  have e : ∀ t w z, G t w z = ((T:ℝ)^(-k)/factor T) * H (T*t) w (x+Real.sqrt T*z) := by
    intro t w z
    apply mul_left_cancel₀ hf
    rw [← mul_assoc (factor T),mul_div_cancel₀ _ hf]
    exact probe_change hT hg hs x y u t w z
  have a := local_zoom W hT e p l q j
  simp only [mul_div_cancel₀ _ hf] at a
  filter_upwards [ae_all_iff.mpr fun n => a (denseSeq ℝ≥0 n)] with w hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (noise W hT x) q j).1.1 w)
    (continuous_const.mul (((localIntegral_spec W p l).1.1 w).comp
      (continuous_const.mul continuous_id))) (funext hw))

theorem white_traces (hT : 0 < T) (hs : 0 < S) (x y : ℝ) (sol : Gaussian.WeakSolution W γ ν X u) :
    let k := powerIndex 2 γ
    let z := x+Real.sqrt T*y
    ∃ M N, Trace P F ν X (T*S) z M ∧
      Trace P (changed F hT) (focus T k x ν) (process T k x X) S y N ∧
      ∀ᵐ w ∂P, (∀ t, N t w = (T:ℝ)^(-k) * M (T*t) w) ∧
        endpoint (focus T k x ν) S y N w = (T:ℝ)^(-k) * endpoint ν (T*S) z M w := by
  intro k z
  obtain ⟨M,hM,p,l,a⟩ := gaussian_trace sol (mul_pos hT hs) z
  obtain ⟨N,hN,q,j,b⟩ := gaussian_trace (white_weak hT x sol) hs y
  have c := probe_walsh W hT sol.admissible.2 (S:=S) le_rfl x y u p l q j
  refine ⟨M,N,hM,hN,?_⟩
  filter_upwards [a,b,c] with w ha hb hc
  have e (t : ℝ≥0) : N t w = (T:ℝ)^(-k) * M (T*t) w := by
    rw [hb t,ha (T*t),hc t]
    exact mul_left_comm _ _ _
  refine ⟨e,?_⟩
  rw [endpoint,endpoint,e S,evolve hT (NNReal.coe_pos.mpr hs),NNReal.coe_mul,mul_add]

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.probe_change
#print axioms Unified.Local17.Zoom.probe_change
#check Unified.Local17.Zoom.probe_walsh
#print axioms Unified.Local17.Zoom.probe_walsh
#check Unified.Local17.Zoom.white_traces
#print axioms Unified.Local17.Zoom.white_traces
