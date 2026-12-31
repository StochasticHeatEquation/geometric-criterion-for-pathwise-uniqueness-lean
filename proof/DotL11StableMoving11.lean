import DotL11Split
import Unified.Local16.UniformClockRootPaths
import Unified.MildRestart

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.StableMoving11
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open Unified.Local16.ClockRoot (MarkedEquation)

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {i : Stable.Index} {D : MarkedPRM i P F}
    {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization i.val}
    {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : Unified.Laplace30.State}

/-- The smoothed predictable test at the original physical cut, including its
last mark. This is a signed amplitude; we impose no positivity or L² condition. -/
def smoothSignal (r : Regularization i.val) (γ : ℝ) (T : ℝ≥0) (δ : ℝ)
    (a : Paths.Field Ω) (n : ℕ) (f : Shape) :=
  stopField (fun ω => (cut a T n ω : WithTop ℝ≥0))
    (fun t ω y => (amplitude r.scheme γ a t ω y : ℝ) * f ((T:ℝ)+δ-t) y)

theorem smooth_pred (hp : Paths.PredictableField F.predictable a)
    (r : Regularization i.val) (γ : ℝ) (T : ℝ≥0) (δ : ℝ) (n : ℕ)
    {f : Shape} (hf : Measurable (Function.uncurry f)) :
    PredictableField F (smoothSignal r γ T δ a n f) := by
  apply PredictableField.stopField _ (cut_stop hp T n)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      amplitude r.scheme γ a p.1.1 p.1.2 p.2) := amplitude_pred r.scheme γ hp
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => f ((T:ℝ)+δ-p.1.1) p.2) := hf.comp ((measurable_const.sub (measurable_coe_nnreal_real.comp ht)).prodMk measurable_snd)
  exact (measurable_coe_nnreal_real.comp ha).mul hv

theorem profiles_nonneg {f q : ℕ → Shape} {C : ℝ}
    (h : Profiles K e R δ T f q C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.bound 0 ((T:ℝ)+δ) ⟨by linarith [T.coe_nonneg],le_rfl⟩ 0)

/-- The common dominating amplitude is on the original whole PRM clock.
The actual smoothed integrals themselves stay on the smaller original cut. -/
def majorant (r : Regularization i.val) (γ C : ℝ) (a : Paths.Field Ω) :
    Ω × Stable.Point → ℝ :=
  timeMarkField 1 (amplitude r.scheme γ a) (fun _ => C)

theorem majorant_cost (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    {C : ℝ} (hC : 0 ≤ C) : LocalCost i P (majorant r γ C a) := by
  change MarkedPath D r.scheme γ μ X a at sol
  have hr := Unified.Stable.root_input (show MarkedEquation D r.scheme γ μ X a from
    ⟨sol.data,sol.equation⟩)
  exact timeMarkField_localCost (B:=C) (f:=fun _ => C) hr.predictable hr.nonneg
    (fun _ => by simp [Real.norm_eq_abs,abs_of_nonneg hC]) hr.global_clock

theorem marks_smooth_bound {f q : ℕ → Shape} {C : ℝ}
    (h : Profiles K e R δ T f q C) (n j : ℕ) (z : Ω × Stable.Point) :
    |marks (smoothSignal r γ T δ a n (f j)) z| ≤ |majorant r γ C a z| := by
  have hC := profiles_nonneg h
  unfold marks Unified.Local16.driver smoothSignal majorant timeMarkField stopField
  dsimp only
  by_cases ht : 0 < z.2.1 ∧ (z.2.1:WithTop ℝ≥0) ≤ (cut a T n z.1:WithTop ℝ≥0)
  · have htT := (WithTop.coe_le_coe.mp ht.2).trans (cut_le a T n z.1)
    have hv : (T:ℝ)+δ-z.2.1 ∈ Icc δ ((T:ℝ)+δ) := by
      exact ⟨by linarith [NNReal.coe_le_coe.mpr htT],sub_le_self _ z.2.1.coe_nonneg⟩
    rw [ite_eq_left ht]
    simp only [Real.rpow_one,abs_mul,abs_of_nonneg hC]
    have hb : |f j ((T:ℝ)+δ-z.2.1) z.2.2.1| ≤ C := by
      simpa only [Real.norm_eq_abs] using h.bound j _ hv _
    rw [mul_comm C |(amplitude r.scheme γ a z.2.1 z.1 z.2.2.1 : ℝ)|]
    gcongr
  · simp only [ht,ite_false,zero_mul,abs_zero,abs_nonneg]

omit [IsProbabilityMeasure P] in
theorem cost_mono_abs {f g : Ω × Stable.Point → ℝ} (hg : LocalCost i P g)
    (h : ∀ z, |f z| ≤ |g z|) : LocalCost i P f := by
  intro t
  filter_upwards [hg t] with ω hω
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hω
  have e : ‖f (ω,p)‖ₑ ≤ ‖g (ω,p)‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h _)
  exact min_le_min (pow_le_pow_left₀ zero_le e _) e

theorem smooth_cost (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    {f q : ℕ → Shape} {C : ℝ} (h : Profiles K e R δ T f q C) (n j : ℕ) :
    LocalCost i P (marks (smoothSignal r γ T δ a n (f j))) :=
  cost_mono_abs (majorant_cost sol (profiles_nonneg h)) (marks_smooth_bound h n j)

/-- The canonical smooth stochastic integral is defined against the very
same PRM used by actualNoise, never a new driving measure. -/
def smoothNoise (D : MarkedPRM i P F)
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    {f q : ℕ → Shape} {C : ℝ} (h : Profiles K e R δ T f q C) (n j : ℕ) : ℝ≥0 → Ω → ℝ :=
  D.integral (smooth_cost sol h n j)
    (marks_pred (smooth_pred (scheme_data sol).predictable r γ T δ n (h.meas j)))

theorem smooth_compensated
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    {f q : ℕ → Shape} {C : ℝ} (h : Profiles K e R δ T f q C) (n j : ℕ) :
    Compensated D (marks (smoothSignal r γ T δ a n (f j))) (smoothNoise D sol h n j):= 
  let hc := smooth_cost sol h n j
  let hp := marks_pred (smooth_pred (scheme_data sol).predictable r γ T δ n (h.meas j))
  (D.integral_spec hc hp).compensated hp hc

omit m in
theorem marks_smooth_limit {f q : ℕ → Shape} {C : ℝ}
    (h : Profiles K e R δ T f q C) (n : ℕ) (z : Ω × Stable.Point) :
    Tendsto (fun j => marks (smoothSignal r γ T δ a n (f j)) z) atTop
      (𝓝 (marks (signal r γ K e R δ T a n) z)) := by
  unfold marks Unified.Local16.driver smoothSignal signal stopField
  by_cases ht : 0 < z.2.1 ∧ (z.2.1:WithTop ℝ≥0) ≤ (cut a T n z.1:WithTop ℝ≥0)
  · have htT := (WithTop.coe_le_coe.mp ht.2).trans (cut_le a T n z.1)
    have hv : (T:ℝ)+δ-z.2.1 ∈ Icc δ ((T:ℝ)+δ) := by
      exact ⟨by linarith [NNReal.coe_le_coe.mpr htT],sub_le_self _ z.2.1.coe_nonneg⟩
    simp only [ht]
    exact (tendsto_const_nhds.mul (h.limit _ hv _)).mul tendsto_const_nhds
  · simp only [ht,ite_false,zero_mul]
    exact tendsto_const_nhds

theorem actual_compensated (ok : RootAux.Admissible i.val γ)
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (n : ℕ) :
    Compensated D (marks (signal r γ K e R δ T a n))
      (actualNoise ok sol hk he hd R T n) := by
  have hp := signal_pred (scheme_data sol).predictable r γ K e R δ T n
  have hc : LocalCost i P (marks (signal r γ K e R δ T a n)) := marks_cost hp (signalCost_ne i.val K e δ n)
    (signal_clock ok r (scheme_data sol).predictable hk he hd R T n)
  exact (D.integral_spec hc (marks_pred hp)).compensated (marks_pred hp) hc

/-- The stable NoiseLimit is the original probability convergence, proved by
dominated signed compensated integration, including αγ=1. -/
theorem smooth_noiseLimit (ok : RootAux.Admissible i.val γ)
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    {f q : ℕ → Shape} {C : ℝ} (h : Profiles K e R δ T f q C) (n : ℕ) :
    NoiseLimit P T δ (smoothNoise D sol h n)
      (actualNoise ok sol hk he hd R T n) := by
  intro s hs
  exact Compensated.dominated (smooth_compensated sol h n)
    (actual_compensated ok sol hk he hd n) (majorant_cost sol (profiles_nonneg h))
    (marks_smooth_bound h n) (marks_smooth_limit h n) (clock ((T:ℝ)+δ) s)

/-- Exact relation of the canonical stopped approximant to any full smooth
compensated process. This is the original endpoint-inclusive physical cut. -/
theorem smooth_mark_preStop (n : ℕ) (f : Shape) :
    timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T (fun t => f ((T:ℝ)+δ-t))) -
      (later (cut a T n)).indicator
        (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T (fun t => f ((T:ℝ)+δ-t)))) =
    marks (smoothSignal r γ T δ a n f) := by
  funext z
  unfold later timeMarkField Mild.onTime marks Unified.Local16.driver smoothSignal stopField
  dsimp only
  by_cases ht : z.2.1 ≤ cut a T n z.1
  · have htT := ht.trans (cut_le a T n z.1)
    by_cases hp : 0 < z.2.1
    · have hs : z.2.1 ∈ Ioc 0 T := ⟨hp,htT⟩
      simp only [Pi.sub_apply,Set.indicator_of_notMem (show z ∉ {z | cut a T n z.1 < z.2.1} from not_lt.mpr ht),
        Real.rpow_one,Set.indicator_of_mem hs,sub_zero,hp,WithTop.coe_le_coe.mpr ht,and_true,ite_true]
      ring
    · have hz : z.2.1 ∉ Ioc 0 T := fun h => hp h.1
      simp [Pi.sub_apply,not_lt.mpr ht,hp,hz]
  · have hl : cut a T n z.1 < z.2.1 := lt_of_not_ge ht
    have hnot : ¬ ((z.2.1:WithTop ℝ≥0) ≤ (cut a T n z.1:WithTop ℝ≥0)) :=
      fun h => ht (WithTop.coe_le_coe.mp h)
    have hh : ¬ (0 < z.2.1 ∧ (z.2.1:WithTop ℝ≥0) ≤ (cut a T n z.1:WithTop ℝ≥0)) :=
      fun h => hnot h.2
    rw [ite_eq_right hh]
    simp [Pi.sub_apply,hl]

theorem smooth_noise_eq_stopped
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    {f q : ℕ → Shape} {C : ℝ} (h : Profiles K e R δ T f q C) (n j : ℕ)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D
      (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T (fun t => f j ((T:ℝ)+δ-t)))) I) :
    ∀ᵐ ω ∂P, ∀ t, smoothNoise D sol h n j t ω = I (min (cut a T n ω) t) ω := by
  have hc := hi.sub (hi.after_stop (cut_stop (scheme_data sol).predictable T n))
  rw [smooth_mark_preStop (r:=r) (γ:=γ) (T:=T) (δ:=δ) (a:=a) n (f j)] at hc
  filter_upwards [(smooth_compensated sol h n j).unique hc] with ω hω t
  have e := hω t
  change smoothNoise D sol h n j t ω = I t ω - (I t ω - I (min (cut a T n ω) t) ω) at e
  rw [e]
  ring

#print axioms smooth_noiseLimit
#print axioms smooth_noise_eq_stopped
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.StableMoving11
