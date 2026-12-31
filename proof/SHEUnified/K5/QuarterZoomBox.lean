import QuarterHeat
import SinglePower
import TraceEvents

open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal

noncomputable section
namespace SHEUnified.K5
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {k z L q C : ℝ}

/-- The focus at terminal time one and residual time one quarter. -/
def sample (X : Paths.Process Ω) (k z : ℝ) (w : Ω) :=
  zoomState (X (1 - 1/4 : ℝ).toNNReal w) (1/4) k z

omit m in
theorem sample_eq (X : Paths.Process Ω) (k z : ℝ) :
    sample X k z = quarterState X k 1 1 0 z := by
  funext w
  simp [sample, quarterState, boxPoint]

/-- The initial law is deterministic only almost surely. -/
theorem sample_mean (mean : backwardHeat P F X) (init : ∀ᵐ w ∂P, X 0 w = μ)
    (k z : ℝ) {D : ℝ} (hd : 0 < D) :
    Integrable (fun w => heatMoment (sample X k z w) D) P ∧
    (∫ w, heatMoment (sample X k z w) D ∂P) =
      4^k * HeatStart.evolve μ ((3+D)/4) z := by
  rw [sample_eq]
  obtain ⟨i,e⟩ := quarterMeanLaw mean (s := 1) (T := 1) zero_lt_one le_rfl hd 0 z k
  refine ⟨i,?_⟩
  rw [← integral_condExp (F.le (1-1 : ℝ).toNNReal), integral_congr_ae e]
  have h : (fun w => (4:ℝ)^k * HeatStart.evolve (initialZoom X k 1 1 0 w) ((3+D)/4) z)
      =ᵐ[P] (fun _ => (4:ℝ)^k * HeatStart.evolve μ ((3+D)/4) z) := by
    filter_upwards [init] with w hw
    rw [heatZoomAt X 1 0 z k zero_lt_one (by positivity : 0 < (3+D)/4)]
    simp [hw, boxPoint]
  rw [integral_congr_ae h]
  simp

omit [IsProbabilityMeasure P] in
theorem sample_power (mom : smoothedPowers P μ X k q C)
    (box : hitBox L μ) (hz : |z| ≤ 1) (hq : 1 < q) (hc : 0 ≤ C) :
    Integrable (fun w => heatMoment (sample X k z w) 1 ^ q) P ∧
    (∫ w, heatMoment (sample X k z w) 1 ^ q ∂P) ≤
      powerFactor k q C * (1 + (shiftHigh * L)^q) := by
  have e : (fun w => heatMoment (sample X k z w) 1 ^ q) =
      (fun w => probePower (1/4) k (1/4) z q (X (3*(1/4) : ℝ).toNNReal w)) := by
    funext w
    rw [sample_eq, quarterKernel X 1 0 z k zero_lt_one zero_lt_one]
    norm_num [boxPoint, probePower]
  rw [e]
  obtain ⟨i,b⟩ := probeAtQuarter mom (by norm_num : (0:ℝ) < 1/4) z
  refine ⟨i,b.trans ?_⟩
  have pp : 0 ≤ powerFactor k q C := by unfold powerFactor; positivity
  apply mul_le_mul_of_nonneg_left _ pp
  rw [show (4:ℝ)*(1/4) = 1 by norm_num, probePower, Real.one_rpow, one_mul]
  exact add_le_add le_rfl (Real.rpow_le_rpow (HeatStart.nonneg _ _ _)
    (heatBoxUpper box (by norm_num : (1:ℝ) ∈ Icc (1:ℝ) 65) (abs_le.mp hz))
    (zero_lt_one.trans hq).le)

/-- The constants in the unit-time specialization of quarterFromHeat are
chosen before the solution, unlike an existential choice for a fixed path. -/
def floorZ (k L : ℝ) := (4:ℝ)^k * (L⁻¹ / (shiftLow * L^2))

def budget (k L q C : ℝ) :=
  (4:ℝ)^k * (shiftHigh * L) + powerFactor k q C * (1 + (shiftHigh * L)^q)

theorem sample_cut (mean : backwardHeat P F X) (init : ∀ᵐ w ∂P, X 0 w = μ)
    (mom : smoothedPowers P μ X k q C) (hl : 0 < L) (box : hitBox L μ)
    (hz : |z| ≤ 1) (hq : 1 < q) (hc : 0 ≤ C) :
    cutHeat P univ (sample X k z) (floorZ k L) (budget k L q C) q := by
  have ph := shiftHighPos
  have pp : 0 ≤ powerFactor k q C := by unfold powerFactor; positivity
  obtain ⟨i,e⟩ := sample_mean mean init k z zero_lt_one
  obtain ⟨j,f⟩ := sample_power mom box hz hq hc
  refine ⟨i.integrableOn, ?_, j.integrableOn, ?_, ?_⟩
  · rw [setIntegral_univ, e, show (3+(1:ℝ))/4 = 1 by norm_num]
    simpa [floorZ] using mul_le_mul_of_nonneg_left
      (heatBoxLower hl box (abs_le.mp hz)) (by positivity : 0 ≤ (4:ℝ)^k)
  · simpa [budget] using f.trans (le_add_of_nonneg_left
      (by positivity : 0 ≤ (4:ℝ)^k * (shiftHigh * L)))
  · intro D hD
    have d : 0 < D ∧ (3+D)/4 ∈ Icc (1:ℝ) 65 := by
      rcases (show D = 128 ∨ D = 256 from hD) with rfl|rfl <;> norm_num
    obtain ⟨iD,eD⟩ := sample_mean mean init k z d.1
    refine ⟨iD.integrableOn, ?_⟩
    rw [setIntegral_univ,eD]
    simpa [budget] using (mul_le_mul_of_nonneg_left
      (heatBoxUpper box d.2 (abs_le.mp hz)) (by positivity : 0 ≤ (4:ℝ)^k)).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ powerFactor k q C * (1 + (shiftHigh * L)^q)))

/-- The indicator of one box need only be positive on that box.
Use the cutoff inside quarterPositive with this single choice of A. -/
theorem box_probability {Y : Ω → FiniteMeasure ℝ} (my : ∀ d : ℝ, 0 < d → Measurable (fun w => heatMoment (Y w) d))
    {a B A R : ℝ} (est : cutHeat P univ Y a B q)
    (hq : 1 < q) (ha : 0 < A) (hr : 0 < R)
    (balance : A⁻¹ + R/A * B + R^(1-q) * B = a/2) :
    (a/2)/R ≤ P.real {w | hitBox A (Y w)} := by
  let E := {w | hitBox A (Y w)}
  have me : MeasurableSet E :=
    (measurableSet_le measurable_const (my 1 zero_lt_one)).inter
      (measurableSet_le (my 128 (by norm_num))
        measurable_const)
  let φ : FiniteMeasure ℝ → ℝ := {ν | hitBox A ν}.indicator 1
  have nn (ν) : 0 ≤ φ ν := by
    apply indicator_nonneg
    intro x _
    exact zero_le_one
  have onbox (ν) (h : hitBox A ν) : (1:ℝ) ≤ φ ν := by
    rw [show φ ν = 1 from indicator_of_mem (show ν ∈ {x | hitBox A x} from h) _]
  have idφ : (fun w => φ (Y w)) = E.indicator (1 : Ω → ℝ) := by
    funext w
    simp [φ, E, Set.indicator]
  obtain ⟨iz,lo,iq,hi,wide⟩ := est
  obtain ⟨iy,hy⟩ := wide 128 (by simp)
  simp only [integrableOn_univ, setIntegral_univ] at iz lo iq hi iy hy
  have one : Integrable (fun _ : Ω => A⁻¹) P := integrable_const _
  have ip : Integrable (fun w => φ (Y w)) P := by
    rw [idφ]
    exact (integrable_const (1:ℝ)).indicator me
  have u := iy.const_mul (R/A)
  have v := iq.const_mul (R^(1-q))
  have w := ip.const_mul (R/1)
  have e := integral_mono iz (((one.add u).add v).add w)
    (fun ω => cutEnvelope ha hr zero_lt_one hq nn onbox (Y ω))
  rw [integral_add' ((one.add u).add v) w, integral_add' (one.add u) v,
    integral_add' one u, integral_const_mul, integral_const_mul, integral_const_mul,
    idφ, integral_indicator_one me, integral_const, smul_eq_mul, div_one] at e
  have pu : P.real univ = 1 := by simp
  rw [pu, one_mul] at e
  rw [pu, mul_one] at lo hi hy
  change (a/2)/R ≤ P.real E
  rw [div_le_iff₀' hr]
  linarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ R/A),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ R^(1-q))]

/-- The driver fixes the deterministic constant in the smoothed moment estimate. -/
def driverBound (α γ q : ℝ) :=
  if h : α ∈ Stable.Index then jumpBound ⟨α,h⟩ γ q else whiteBound γ q

def Power (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (α γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  (α = 2 ∧ ∃ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u) ∨
  ∃ (d : Stable.Index) (N : Stable.MarkedPRM d P F),
    α = d.val ∧ Stable.LocalWeakSolution N γ μ X u

theorem power_moments [F.IsRightContinuous] [F.IsComplete P]
    {α γ : ℝ} {u : Paths.Field Ω} (sol : Power P F α γ μ X u)
    (hq : 1 < q) (hα : q < α) :
    Adapted F X ∧ (∀ᵐ w ∂P, X 0 w = μ) ∧ backwardHeat P F X ∧
    smoothedPowers P μ X (scaling α γ) q (driverBound α γ q) := by
  rcases sol with ⟨rfl,W,s⟩ | ⟨d,N,rfl,s⟩
  · rw [driverBound, dite_eq_right (by norm_num [Stable.Index] : (2:ℝ) ∉ Stable.Index)]
    exact ⟨s.paths.adapted, s.paths.initial, gaussianBackwardHeat s, gaussianPowers s hq.le⟩
  · rw [driverBound, dite_eq_left d.property]
    exact ⟨s.paths.adapted, s.paths.initial, stableBackwardHeat s, stablePowers s hq.le hα⟩

theorem choose_box (k : ℝ) (hl : 0 < L) (hq : 1 < q) (hc : 0 ≤ C) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ 0 < budget k L q C ∧
      0 < (floorZ k L / 2) / R ∧
      A⁻¹ + R/A * budget k L q C + R^(1-q) * budget k L q C = floorZ k L / 2 := by
  have ph := shiftHighPos
  have pl := shiftLowPos
  have pa : 0 < floorZ k L := by unfold floorZ; positivity
  have pb : 0 < budget k L q C := by unfold budget powerFactor; positivity
  obtain ⟨A,R,hA,hR,eq⟩ := cutoffNumbers pa pb hq
  exact ⟨A,R,hA,hR,pb,by positivity,eq⟩

theorem sample_measurable (ad : Adapted F X) (k z d : ℝ) (hd : 0 < d) :
    Measurable (fun w => heatMoment (sample X k z w) d) := by
  have mt : Measurable (X (1-1/4 : ℝ).toNNReal) := ad.measurable
  unfold sample
  exact zoomApply mt (heatMomentMeas hd) (1/4) k z

theorem apply_box {A R : ℝ} (ad : Adapted F X)
    (cut : cutHeat P univ (sample X k z) (floorZ k L) (budget k L q C) q)
    (hq : 1 < q) (hA : 0 < A) (hR : 0 < R)
    (eq : A⁻¹ + R/A * budget k L q C + R^(1-q) * budget k L q C = floorZ k L / 2) :
    Integrable (fun w => heatMoment (sample X k z w) 256) P ∧
    (∫ w, heatMoment (sample X k z w) 256 ∂P) ≤ budget k L q C ∧
    (floorZ k L/2)/R ≤ P.real {w | hitBox A (sample X k z w)} := by
  obtain ⟨i,b⟩ := cut.2.2.2.2 256 (by simp)
  have my := sample_measurable ad k z
  rw [integrableOn_univ] at i
  rw [setIntegral_univ, show P.real univ = 1 by simp, mul_one] at b
  exact ⟨i,b,box_probability my cut hq hA hR eq⟩

theorem driver_nonneg (α γ q : ℝ) : 0 ≤ driverBound α γ q := by
  unfold driverBound
  split <;> exact ENNReal.toReal_nonneg

/-- All three constants precede the choice of probability space, starting
measure, weak solution and centre. The upper moment uses 256, the box 128. -/
theorem quarter_zoom_box {α γ L : ℝ} (hα : 1 < α) (hl : 0 < L) :
    ∃ A M δ : ℝ, 0 < A ∧ 0 < M ∧ 0 < δ ∧
      ∀ {S : Type v} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 ms} [G.IsRightContinuous] [G.IsComplete Q]
        {ν : FiniteMeasure ℝ} {Y : Paths.Process S} {u : Paths.Field S},
        hitBox L ν → Power Q G α γ ν Y u → ∀ z : ℝ, |z| ≤ 1 →
          let ξ := sample Y (scaling α γ) z
          Integrable (fun w => heatMoment (ξ w) 256) Q ∧
          (∫ w, heatMoment (ξ w) 256 ∂Q) ≤ M ∧
          δ ≤ Q.real {w | hitBox A (ξ w)} := by
  let q := (1+α)/2
  have hq : 1 < q := by unfold q; linarith
  have hqa : q < α := by unfold q; linarith
  have hc := driver_nonneg α γ q
  obtain ⟨A,R,hA,hR,pb,pd,eq⟩ := choose_box (scaling α γ) hl hq hc
  refine ⟨A,_,_,hA,pb,pd,?_⟩
  intro S ms Q prob G rc comp ν Y u box sol z hz
  obtain ⟨ad,init,mean,mom⟩ := power_moments sol hq hqa
  exact apply_box ad (sample_cut mean init mom hl box hz hq hc) hq hA hR eq

end SHEUnified.K5
