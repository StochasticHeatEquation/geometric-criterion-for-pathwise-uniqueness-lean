import Unified.Laplace30.OrderSites
import Unified.Laplace30.WeakSlices
import Unified.Local16.CoefficientGenerator14
import Unified.MildSmoothed
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Local16 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Gaussian Shift.Endpoint
universe u
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T γ δ : ℝ} {b : Strong.Fixed 2}
    {μ : State} {N : Paths.Process Ω} {v : Paths.Field Ω}

theorem point_limit (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ClockRoot.WhiteEquation W b.scheme γ μ N v)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    {p : ℝ × ℝ} (hs : p ∈ slab T) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hd' : ∀ n, 0 < d n)
    (hj : MemLp (ray T b.ξ γ (stopField τ (realField v)) p) 2 (planeNoise P))
    (hm : ∀ n, MemLp (smoothRay (d n) T b.ξ γ (stopField τ (realField v)) p) 2 (planeNoise P))
    (hp : Tendsto (fun n => ∫ z, (smoothRay (d n) T b.ξ γ (stopField τ (realField v)) p z -
        ray T b.ξ γ (stopField τ (realField v)) p z)^2 ∂planeNoise P) atTop (𝓝 0))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => evolve (N p.1.toNNReal ω) (d n) p.2) atTop
        (𝓝 (row (frame T (realField v)) p ω))) :
    ∃ Y, Reads W Y (ray T b.ξ γ (stopField τ (realField v)) p) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
        row (frame T (realField v)) p ω - lineStart μ p = Y ω := by
  have hx : Tendsto (fun n => p.1+d n) atTop (𝓝 p.1) := by
    simpa only [add_zero] using hd.const_add p.1
  have hl := shift_evolve μ (p := p) (d := d) hs.1.1 hx
  refine reads_closed_tail (W := W) (D := fun ω => (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω)
    (X := fun n ω => evolve (N p.1.toNNReal ω) (d n) p.2 - evolve μ (p.1+d n) p.2)
    (H := fun n => smoothRay (d n) T b.ξ γ (stopField τ (realField v)) p)
    (G := ray T b.ξ γ (stopField τ (realField v)) p)
    (R := fun ω => row (frame T (realField v)) p ω - lineStart μ p)
    (hy.mono fun ω hw => hw.sub hl) hj hp ?_
  filter_upwards [hx.eventually (gt_mem_nhds hs.1.2)] with n hn
  exact smooth_read_weak (δ := d n) hg hg' h hs (hd' n) hn ht (hm n)


def TraceAlong (P : Measure Ω) (T : ℝ) (N : Paths.Process Ω) (v : Paths.Field Ω)
    (r : ℕ → ℕ) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ slab T → ∀ᵐ ω ∂P,
    Tendsto (fun k => evolve (N p.1.toNNReal ω) (lag (r k)) p.2) atTop
      (𝓝 (row (frame T (realField v)) p ω))

theorem local_clips (hT : 0 < T) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ClockRoot.WhiteEquation W b.scheme γ μ N v)
    (tr : ∀ r : ℕ → ℕ, StrictMono r →
      ∃ q : ℕ → ℕ, StrictMono q ∧ TraceAlong P T N v (r ∘ q)) (k : ℕ) :
    clippedLine W μ T b.ξ γ (realField v) (energyStop (realField v) k) := by
  let τ := energyStop (realField v) k
  let u := stopField τ (realField v)
  have hv := real_pred h.choose.predictable
  have ht := hv.isStoppingTime_energyStop k
  have hu : PredictableField F u := hv.stopField ht
  have hi : MemLp (burn T b.ξ γ u) 2 (planeNoise P) :=
    burn_L2 b.pos hg hg' (frame_stop_L2 T hv k)
  have hd : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,hr,he⟩ := smooth_subseq hT hu hi
  obtain ⟨q,hq,hs⟩ := tr r hr
  filter_upwards [he,ray_sections hT hu hi,hs,
    ae_all_iff.mpr (fun n => smooth_sections hT hu hi (lag (r (q n))))] with p hp hj hy hm
  intro hsl
  exact point_limit (d := fun n => lag (r (q n))) hg hg' h ht hsl
    (hd.comp (hr.tendsto_atTop.comp hq.tendsto_atTop))
    (fun n => (lag_mem (r (q n))).1) hj hm (hp.comp hq.tendsto_atTop) (hy hsl)

end Unified.Laplace30.WhiteGrid
