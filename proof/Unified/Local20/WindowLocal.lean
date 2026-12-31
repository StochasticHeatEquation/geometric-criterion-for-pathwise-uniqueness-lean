import Unified.Local20.WindowEquation
import Unified.RegularBudget
import Unified.RegularJumpStop

/-! Localize a time-dependent test at any bounded stop and the power
clock. The endpoint version below follows Regular.jump_stop. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Stable Mild HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}

def cap (τ : Ω → ℝ≥0) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (ρ ω) (τ ω : WithTop ℝ≥0)).untop
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne

omit m in
theorem cap_eq (τ : Ω → ℝ≥0) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (cap τ ρ ω : WithTop ℝ≥0) = min (ρ ω) (τ ω : WithTop ℝ≥0) := WithTop.coe_untop _ _

variable {ρ : Ω → WithTop ℝ≥0}
omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cap_stop (hτ : Stopped F τ) (hρ : IsStoppingTime F ρ) : Stopped F (cap τ ρ) := by
  unfold Stopped
  simp_rw [cap_eq]
  exact hρ.min hτ

theorem cut_integral (hu : Paths.PredictableField F.predictable u) (hg : Measurable g)
    (hi : Compensated D (timeMarkField γ u g) I)
    (hτ : Stopped F τ) (ht : ∀ ω, τ ω ≤ T) :
    Compensated D (markedSlice (fun ω s y =>
        stopField (fun w => (τ w : WithTop ℝ≥0)) (Gaussian.integrand γ u g) s ω y) 0 T univ)
      (fun t ω => I (min (τ ω) t) ω) := by
  have hj := hi.sub (hi.after_stop hτ)
  have he : I - (fun t ω => I t ω - I (min (τ ω) t) ω) =
      fun t ω => I (min (τ ω) t) ω := by ext; simp
  rw [he] at hj
  refine hj.congr_field (markedSlice_pred
    (H := fun ω s y => stopField (fun w => (τ w : WithTop ℝ≥0)) (Gaussian.integrand γ u g) s ω y)
    ((Gaussian.predictable_integrand hu γ hg).stopField hτ) MeasurableSet.univ 0 T) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (no_fixed_time a 0)] with z hz
  have hp : 0 < z.2.1 := lt_of_le_of_ne bot_le hz.symm
  simp only [Pi.sub_apply,markedSlice,indicator,mem_inter_iff,mem_univ,mem_preimage,
    mem_Ioc,hp,true_and,stopField,Gaussian.integrand,timeMarkField,later,mem_ofPred_eq,
    ← not_le,WithTop.coe_le_coe]
  by_cases hc : z.2.1 ≤ τ z.1
  · simp [hc,hc.trans (ht z.1)]
  · simp [hc]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_budget (hu : Paths.PredictableField F.predictable u) (hg : Good g)
    (hj : 0 ≤ γ) (hτ : Stopped F τ) (T : ℝ≥0) {n : ℕ}
    (hr : IsStoppingTime F (Regular.limitStop (fun _ => μ) u (a.val*γ) n)) :
    let σ := cap τ (Regular.limitStop (fun _ => μ) u (a.val*γ) n)
    (∫⁻ ω, Tail.clock a.val 0 T (stopField (fun w => (σ w : WithTop ℝ≥0))
       (Gaussian.integrand γ u g)) ω ∂P) < ∞ := by
  have ha := zero_lt_one.trans a.property.1
  obtain ⟨C,hC⟩ := hg.2
  have hk := (ENNReal.rpow_lt_top_of_nonneg ha.le (ENNReal.ofReal_ne_top (r := C))).ne
  have hb := Regular.limitStop_bound (P := P) hu (mul_nonneg ha.le hj) hr T
  rw [Regular.source,lintegral_indicator (measurableSet_Ioc.preimage measurable_fst),
    ← Conv.spaceTime_eq] at hb
  dsimp only
  rw [Regular.stopped_clock_mean hu (cap_stop hτ hr) hj ha hg.1 T]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hk)
    (hb.trans_lt (by finiteness)))
  rw [← lintegral_const_mul' _ _ hk]
  refine lintegral_mono fun p => mul_le_mul' (ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (hC _)) ha.le) ?_
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro ω hw
  exact le_trans hw ((cap_eq _ _ ω).trans_le (min_le_left ..))

theorem cut_center (px : Stable.LocalSolution D γ μ X u) (hg : Good g)
    (hi : Compensated D (timeMarkField γ u g) I)
    (hτ : Stopped F τ) (ht : ∀ ω, τ ω ≤ T) (n : ℕ) :
    let σ := cap τ (Regular.limitStop (fun _ => μ) u (a.val*γ) n)
    Integrable (fun ω => I (σ ω) ω) P ∧ (∫ ω, I (σ ω) ω ∂P) = 0 := by
  have hu := px.paths.predictable
  have hr := Regular.limitStop_time (measurable_const (a := μ)) hu (a.val*γ) n
  have hs := cap_stop hτ hr
  have hb (ω) : cap τ (Regular.limitStop (fun _ => μ) u (a.val*γ) n) ω ≤ T :=
    le_trans (WithTop.coe_le_coe.mp ((cap_eq _ _ ω).trans_le (min_le_right ..))) (ht ω)
  have ha := zero_lt_one.trans a.property.1
  have hc := cut_budget (P := P) hu hg ((one_div_pos.mpr ha).le.trans px.admissible.1) hτ T hr
  let H := stopField (fun w => (cap τ (Regular.limitStop (fun _ => μ) u (a.val*γ) n) w : WithTop ℝ≥0)) (Gaussian.integrand γ u g)
  have hm := compensated_center (H := fun ω s y => H s ω y) ((Gaussian.predictable_integrand hu γ hg.1).stopField hs)
    (cut_integral hu hg.1 hi hs hb) (G := univ) (by
      simp only [amplitudeClock_eq]
      refine lt_of_le_of_lt (lintegral_mono (g := fun ω => 1 + Tail.clock a.val 0 T
        H ω) ?_) ?_
      · intro ω
        dsimp only
        generalize Tail.clock a.val 0 T H ω = z
        rcases le_total z 1 with h|h
        · exact (ENNReal.rpow_le_one h (by positivity)).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le h
            ((div_le_one ha).mpr a.property.1.le)).trans (by rw [ENNReal.rpow_one]; exact le_add_self)
      · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
        exact ENNReal.add_lt_top.mpr ⟨by finiteness,hc⟩) MeasurableSet.univ
  simpa only [min_eq_left (hb _),Measure.restrict_univ] using hm

end Unified.Local20.Window
#print axioms Unified.Local20.Window.cut_center
