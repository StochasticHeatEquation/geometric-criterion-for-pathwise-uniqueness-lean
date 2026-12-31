import DotBias6.Uniform
import DotBias6.Hit

/-! An entropy increment controls a logarithmic excursion. This argument
only needs optional sampling of the ordinary, nonnegative likelihood. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

def price (w : ℝ) := min (exp w - w - 1) (exp (-w) - (-w) - 1)

theorem price_pos {w : ℝ} (hw : 0 < w) : 0 < price w := by
  have h := Real.add_one_lt_exp hw.ne'
  have h' := Real.add_one_lt_exp (neg_ne_zero.mpr hw.ne')
  exact lt_min (by linarith) (by linarith)

theorem price_le {w u : ℝ} (hw : 0 < w) (hu : w ≤ |u|) :
    price w ≤ exp u - u - 1 := by
  have tangent (v : ℝ) : (u-v+1) * exp v ≤ exp u := by
    have h := Real.add_one_le_exp (u-v)
    rw [Real.exp_sub] at h
    exact (le_div_iff₀ (exp_pos v)).mp h
  rcases le_total 0 u with hp|hp
  · rw [abs_of_nonneg hp] at hu
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hw.le) (sub_nonneg.mpr hu)
    refine (min_le_left ..).trans ?_
    linarith [tangent w]
  · rw [abs_of_nonpos hp] at hu
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
      (show 0 ≤ -w-u by linarith)
    refine (min_le_right ..).trans ?_
    linarith [tangent (-w)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {θ σ τ : Ω → WithTop ℝ≥0} {E w : ℝ}

def logMean (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :=
  ∫ ω, log (stoppedValue Z τ ω) ∂Q

def cut (θ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) := min (s : WithTop ℝ≥0) (θ ω)

def H (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (θ : Ω → WithTop ℝ≥0) (s : ℝ≥0) :=
  logMean Q Z (cut θ s)

theorem cut_stop (hs : IsStoppingTime F θ) (s : ℝ≥0) : IsStoppingTime F (cut θ s) :=
  (isStoppingTime_const F s).min hs

def excursion (Z : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) (w : ℝ) :=
  {ω | w ≤ |log (stoppedValue Z σ ω) - log (stoppedValue Z τ ω)|}

theorem entropy_gain
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (he : EntropyThrough (law P Z T) F Z θ E)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hst : σ ≤ τ) (htθ : τ ≤ θ) (hw : 0 < w) :
    let Q := law P Z T
    price w * Q.real (excursion Z σ τ w) ≤ logMean Q Z τ - logMean Q Z σ := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  have htT (ω) := (htθ ω).trans (hT ω)
  have hsT (ω) := (hst ω).trans (htT ω)
  let x := stoppedValue Z σ
  let y := stoppedValue Z τ
  have hx : Measurable x := (stop_meas hm hc hs hsT).mono hs.measurableSpace_le le_rfl
  have hy : Measurable y := (stop_meas hm hc ht htT).mono ht.measurableSpace_le le_rfl
  have hi := (he σ hs (hst.trans htθ)).1
  have hj := (he τ ht htθ).1
  have hr := ratio_bound hm hn hc h0 hs ht hst htT
  let A := excursion Z σ τ w
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp (hx.log.sub hy.log))
  let R := fun ω => x ω / y ω
  let U := fun ω => log (x ω) - log (y ω)
  have hb : ∀ᵐ ω ∂Q, A.indicator (fun _ => price w) ω ≤ R ω - U ω - 1 := by
    filter_upwards [pos_at_stop hm hn hc h0 hsT,pos_at_stop hm hn hc h0 htT] with ω hp hq
    have hru : exp (U ω) = R ω := by
      unfold U R x y
      rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hq]
    rw [← hru]
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]
      exact price_le hw h
    · rw [indicator_of_notMem h]
      linarith [Real.add_one_le_exp (U ω)]
  have h := integral_mono_ae ((integrable_const (price w)).indicator hA)
    ((hr.1.sub (hi.sub hj)).sub (integrable_const (1 : ℝ))) hb
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_comm _ (price w),
    integral_sub' (hr.1.sub (hi.sub hj)) (integrable_const (1 : ℝ)),integral_sub' hr.1 (hi.sub hj),
    integral_sub' hi hj,integral_const,probReal_univ,one_smul] at h
  unfold logMean
  exact h.trans (by linarith [hr.2])

theorem means_order
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (he : EntropyThrough (law P Z T) F Z θ E)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hst : σ ≤ τ) (htθ : τ ≤ θ) :
    logMean (law P Z T) Z σ ≤ logMean (law P Z T) Z τ :=
  sub_nonneg.mp ((mul_nonneg (price_pos zero_lt_one).le measureReal_nonneg).trans
    (entropy_gain hm hn hc h0 hT he hs ht hst htθ zero_lt_one))

theorem entropy_curve
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hθ : IsStoppingTime F θ) (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (he : EntropyThrough (law P Z T) F Z θ E) :
    let Q := law P Z T
    Monotone (H Q Z θ) ∧ ∀ s : ℝ≥0, 0 ≤ H Q Z θ s ∧ H Q Z θ s ≤ E ∧
      Integrable (fun ω => stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω)) P ∧
      H Q Z θ s = ∫ ω, stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω) ∂P := by
  intro Q
  have mono : Monotone (H Q Z θ) := by
    intro s t hst
    exact means_order hm hn hc h0 hT he (cut_stop hθ s) (cut_stop hθ t)
      (fun _ => min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl) (fun _ => min_le_right ..)
  have hz : H Q Z θ 0 = 0 := by
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hv : (fun ω => log (stoppedProcess Z θ 0 ω)) =ᵐ[Q] (fun _ => 0) := by
      filter_upwards [h0.filter_mono hac.ae_le] with ω h
      rw [stoppedProcess_eq_of_le (show ((0:ℝ≥0):WithTop ℝ≥0) ≤ θ ω from bot_le),
        h,Real.log_one]
    exact (integral_congr_ae hv).trans (by simp)
  refine ⟨mono, fun s => ?_⟩
  have hst : cut θ s ≤ θ := fun _ => min_le_right ..
  have hs := cut_stop hθ s
  have ht (ω) := (hst ω).trans (hT ω)
  have hi := he _ hs hst
  have hu := stop_transfer hm hn hc hs ht (stop_meas hm hc hs ht).log
  exact ⟨hz.symm.trans_le (mono bot_le),hi.2,hu.1.mp hi.1,hu.2⟩

#print axioms entropy_gain
#print axioms entropy_curve
end DotBias6
