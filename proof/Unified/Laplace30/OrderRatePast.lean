import RateClock
import Unified.Laplace30.OrderLocal

/-! The stopped-through-t reader uses exactly F t. No completion of
a product sigma-algebra and no common exceptional set over t are used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder.Site
open Theory11 (Model Forever)
open Theory12 (zeroOutside)
open Theory13.DC30 (RatePast logRate)
set_option maxHeartbeats 480000

theorem joint_right_vector {Ω : Type*} [m : MeasurableSpace Ω] {D : Finset ℤ}
    {X : ℝ≥0 → Ω → Theory11.State D}
    (hm : ∀ s, Measurable (X s))
    (hr : ∀ ω s, ContinuousWithinAt (fun t => X t ω) (Ici s) s) :
    Measurable (Function.uncurry X) := by
  apply Measurable.of_eval
  intro i
  refine Unified.BridgeLimit.joint_of_right (I:=fun t ω => X t ω i) (fun t =>
    (measurable_pi_apply i).comp (hm t)) ?_
  intro ω t
  exact (continuous_apply i).continuousAt.comp_continuousWithinAt ((hr ω t).mono Ioi_subset_Ici_self)

variable {Ω : Type*} [m : MeasurableSpace Ω] {D : Finset ℤ} {F : Filtration ℝ≥0 m}

theorem rate_past {X : ℝ≥0 → Ω → Theory11.State D}
    (ha : Adapted F X)
    (hr : ∀ ω s, ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    {p : Theory11.State D → ℝ} (hp : Measurable p) :
    RatePast F (fun s ω => p (X s.toNNReal ω)) := by
  constructor
  · have mm := joint_right_vector (X:=X) (fun t => (ha t).mono (F.le t) le_rfl) hr
    exact hp.comp (mm.comp (measurable_fst.real_toNNReal.prodMk measurable_snd))
  intro t _
  let Z := fun s : ℝ≥0 => X (min s t.toNNReal)
  have hz : ∀ s, Measurable[F t.toNNReal] (Z s) := fun s =>
    (ha _).mono (F.mono (min_le_right s _)) le_rfl
  have rc : ∀ ω s, ContinuousWithinAt (fun v => Z v ω) (Ici s) s := by
    intro ω s
    have hc : Continuous (fun u : ℝ≥0 => min u t.toNNReal) := continuous_id.min continuous_const
    exact (hr ω (min s t.toNNReal)).comp (f:=fun u => min u t.toNNReal) hc.continuousWithinAt
      (fun u hu => min_le_min (show s ≤ u from hu) (le_refl t.toNNReal))
  have mm := joint_right_vector (m:=F t.toNNReal) (X:=Z) hz rc
  let _ : MeasurableSpace Ω := F t.toNNReal
  have H : Measurable
      (fun z : ℝ × Ω => (z.1.toNNReal,z.2)) := by
    exact measurable_fst.real_toNNReal.prodMk measurable_snd
  have h := hp.comp (mm.comp H)
  have e (v : ℝ) : (min v t).toNNReal = min v.toNNReal t.toNNReal := by
    rcases le_total v t with c | c
    · rw [min_eq_left c,min_eq_left (Real.toNNReal_mono c)]
    rw [min_eq_right c,min_eq_right (Real.toNNReal_mono c)]
  simpa only [Z,Function.comp_def,Function.uncurry,e] using h

variable {P : Measure Ω} [IsProbabilityMeasure P] {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {M : Model D} {X : Ω → Theory11.Path D} {x : Theory11.State D}

theorem forever_past (h : Forever M N (fun _ => 0) (fun _ => x) X)
    {p : Theory11.State D → ℝ} (hp : Measurable p) :
    RatePast F (fun s ω => p (X ω s.toNNReal)) :=
  rate_past (X:=fun t ω => X ω t) (h 0).adapted
    (fun ω s => continuousWithinAt_Ioi_iff_Ici.mp (((h 0).paths ω).isRightContinuous s)) hp

theorem rate_map (D : Finset ℤ) (l ξ γ α : ℝ) (e w : ℤ → ℝ) :
    Measurable (fun z : Theory11.State D =>
      logRate D l α e (Theory13.exponent ξ γ α) (zeroOutside D z) w) := by
  have mz : Measurable (zeroOutside D) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D
    · simp only [zeroOutside,dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [zeroOutside,dite_eq_right hi]
      exact measurable_const
  have mh (i : ℤ) : Measurable (fun z : Theory11.State D => Theory13.ext0 D (zeroOutside D z) i) := by
    unfold Theory13.ext0
    split
    · exact (measurable_pi_apply i).comp mz
    exact measurable_const
  have me (i : ℤ) : Measurable (fun z : Theory11.State D => zeroOutside D z i) :=
    (measurable_pi_apply i).comp mz
  unfold logRate Theory13.heat Theory13.exponent
  fun_prop

theorem original_rate_past (h : Forever M N (fun _ => 0) (fun _ => x) X)
    (l ξ γ α : ℝ) (e w : ℤ → ℝ) :
    RatePast F (fun s ω => logRate D l α e (Theory13.exponent ξ γ α)
      (zeroOutside D (X ω s.toNNReal)) w) :=
  forever_past h (rate_map D l ξ γ α e w)

end Unified.Laplace30.DualOrder.Site
