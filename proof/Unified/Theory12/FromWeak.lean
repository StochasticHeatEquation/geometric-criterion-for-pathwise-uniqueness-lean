import Unified.Theory12.ShiftLimit
import Unified.Theory12.StoppedLimit
import Unified.Theory12.LocalRays
import Unified.Theory12.NativeTrace
import Unified.Theory12.SmoothRead

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

variable [F.IsRightContinuous] [F.IsComplete P]

open Shift.Endpoint HeatStart Couple

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem smooth_sections (hT : 0 < T) {u : ℝ≥0 → Ω → ℝ → ℝ}
    (hu : PredictableField F u) (hi : MemLp (burn T ξ γ u) 2 (planeNoise P)) (δ : ℝ) :
    ∀ᵐ p ∂volume, MemLp (smoothRay δ T ξ γ u p) 2 (planeNoise P) := by
  have hm := (later_square hT measurable_fst measurable_snd.snd (burn_meas T ξ γ hu) hi δ).1
  filter_upwards [hm.aestronglyMeasurable.prodMk_right,hm.integrable_sq.prod_left_ae] with p hp hh
  exact (memLp_two_iff_integrable_sq hp).mpr hh

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem smooth_subseq (hT : 0 < T) {u : ℝ≥0 → Ω → ℝ → ℝ}
    (hu : PredictableField F u) (hi : MemLp (burn T ξ γ u) 2 (planeNoise P)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ p ∂volume,
      Tendsto (fun n => ∫ z, (smoothRay (lag (r n)) T ξ γ u p z -
        ray T ξ γ u p z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  have hd : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold smoothRay ray
  exact later_subseq (ν := planeNoise P) (s := Prod.fst) (y := fun z => z.2.2)
    (b := burn T ξ γ u) (fun n => (lag_mem n).1) hd hT measurable_fst
    measurable_snd.snd (burn_meas T ξ γ hu) hi

theorem shift_evolve (μ : FiniteMeasure ℝ) {p : ℝ × ℝ} (hp : 0 < p.1)
    {d : ℕ → ℝ} (hd : Tendsto (fun n => p.1+d n) atTop (𝓝 p.1)) :
    Tendsto (fun n => evolve μ (p.1+d n) p.2) atTop (𝓝 (lineStart μ p)) := by
  change Tendsto _ _ (𝓝 (evolve μ p.1 p.2))
  have hl : Tendsto (fun n => (p.1+d n,p.2)) atTop (𝓝 (p.1,p.2)) :=
    hd.prodMk_nhds (tendsto_const_nhds (x := p.2))
  simpa only [Function.comp_def] using ((HeatStart.joint_continuous μ hp p.2).tendsto.comp hl)

theorem weak_point (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ N v)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    {p : ℝ × ℝ} (hs : p ∈ slab T) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hd' : ∀ n, 0 < d n)
    (hj : MemLp (ray T ξ γ (stopField τ (realField v)) p) 2 (planeNoise P))
    (hm : ∀ n, MemLp (smoothRay (d n) T ξ γ (stopField τ (realField v)) p) 2 (planeNoise P))
    (hp : Tendsto (fun n => ∫ z, (smoothRay (d n) T ξ γ (stopField τ (realField v)) p z -
        ray T ξ γ (stopField τ (realField v)) p z)^2 ∂planeNoise P) atTop (𝓝 0))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => evolve (N p.1.toNNReal ω) (d n) p.2) atTop
        (𝓝 (row (frame T (realField v)) p ω))) :
    ∃ Y, Reads W Y (ray T ξ γ (stopField τ (realField v)) p) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
        row (frame T (realField v)) p ω - lineStart μ p = Y ω := by
  have hx : Tendsto (fun n => p.1+d n) atTop (𝓝 p.1) := by
    simpa only [add_zero] using hd.const_add p.1
  have hl := shift_evolve μ (p := p) (d := d) hs.1.1 hx
  refine reads_closed_tail (W := W) (D := fun ω => (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω)
    (X := fun n ω => evolve (N p.1.toNNReal ω) (d n) p.2 - evolve μ (p.1+d n) p.2)
    (H := fun n => smoothRay (d n) T ξ γ (stopField τ (realField v)) p)
    (G := ray T ξ γ (stopField τ (realField v)) p)
    (R := fun ω => row (frame T (realField v)) p ω - lineStart μ p)
    (hy.mono fun ω hw => hw.sub hl) hj hp ?_
  filter_upwards [hx.eventually (gt_mem_nhds hs.1.2)] with n hn
  exact smooth_read (δ := d n) hξ hg hg' h hs (hd' n) hn ht (hm n)

theorem weak_clipped (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ N v) (k : ℕ) :
    clippedLine W μ T ξ γ (realField v) (energyStop (realField v) k) := by
  let τ := energyStop (realField v) k
  let u := stopField τ (realField v)
  have hv := real_pred h.paths.predictable
  have ht := hv.isStoppingTime_energyStop k
  have hu : PredictableField F u := hv.stopField ht
  have hi : MemLp (burn T ξ γ u) 2 (planeNoise P) :=
    burn_L2 hξ hg hg' (frame_stop_L2 T hv k)
  have hd : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,hr,he⟩ := smooth_subseq hT hu hi
  filter_upwards [he,ray_sections hT hu hi,trace_rows T h.paths,
    ae_all_iff.mpr (fun n => smooth_sections hT hu hi (lag (r n)))] with p hp hj hy hm
  intro hs
  exact weak_point (d := fun n => lag (r n)) hξ hg hg' h ht hs (hd.comp hr.tendsto_atTop)
    (fun n => (lag_mem (r n)).1) hj hm hp ((hy hs).mono fun _ hw => hw.comp hr.tendsto_atTop)

theorem weak_local_line (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ N v) :
    LocalLine W μ T ξ γ (realField v) :=
  local_line_of_clips (real_pred h.paths.predictable) (native_energy hξ hg hg' h)
    (weak_clipped hT hξ hg hg' h)

end Unified.Theory12
