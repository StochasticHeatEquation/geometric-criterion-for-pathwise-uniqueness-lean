import Unified.Laplace30.DynamicGrid
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

/-- The right-hand limit of the path of left limits is the original value,
including when the path jumps exactly at T. -/
theorem left_after {f : ℝ≥0 → State} (h : IsCadlag f) (t : ℝ≥0)
    {φ : State → ℝ} (hφ : Continuous φ) :
    Tendsto (fun s => φ (f.leftLim s)) (𝓝[>] t) (𝓝 (φ (f t))) := by
  apply (closed_nhds_basis (φ (f t))).tendsto_right_iff.mpr
  intro s hs
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hφ.tendsto _).comp (h.isRightContinuous t).tendsto) hs.1)
  filter_upwards [Ioo_mem_nhdsGT hb] with c hc
  apply (hs.2.preimage hφ).mem_of_mapClusterPt (mapClusterPt_leftLim f c)
  filter_upwards [Ioc_mem_nhdsLE hc.1] with d hd
  exact hu ⟨hd.1,hd.2.trans_lt hc.2⟩

theorem after_times {t H : ℝ} (ht : t < H) {p : ℝ → Prop} (h : ∀ᵐ s ∂volume, p s) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo t H ∧ p (r n)) ∧ Tendsto r atTop (𝓝[>] t) := by
  obtain ⟨u,_,hu,he⟩ := exists_seq_strictAnti_tendsto t
  have pick (n : ℕ) : ∃ s ∈ Ioo t (min H (u n)), p s := by
    by_contra! bad
    have z : volume (Ioo t (min H (u n))) = 0 :=
      measure_mono_null (fun s hs => bad s hs) (ae_iff.mp h)
    rw [Real.volume_Ioo] at z
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min ht (hu n)))).ne' z
  choose r hr hp using pick
  refine ⟨r,fun n => ⟨⟨(hr n).1,(lt_min_iff.mp (hr n).2).1⟩,hp n⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hr n).1⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => (hr n).1.le) (fun n => (lt_min_iff.mp (hr n).2).2.le)

def prior (Z : Paths.Process Ω) (t : ℝ) (ω : Ω) :=
  (fun r => Z r ω).leftLim t.toNNReal

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem prior_after (h : Paths.WeakData P F α μ Z v) {r : ℕ → ℝ}
    (ht : Tendsto r atTop (𝓝[>] (T:ℝ))) {φ : State → ℝ} (hφ : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => φ (prior Z (r n) ω)) atTop (𝓝 (φ (Z T ω))) := by
  have hr : Tendsto (fun n => (r n).toNNReal) atTop (𝓝[>] T) := by
    obtain ⟨he,hg⟩ := tendsto_nhdsWithin_iff.mp ht
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Function.comp_def,Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto _).comp he
    · filter_upwards [hg] with n hn
      have h' : (T:ℝ) < r n := hn
      change T < (r n).toNNReal
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff (T.coe_nonneg.trans_lt h')).mpr h'
  filter_upwards [h.cadlag] with ω hω
  exact (left_after hω T hφ).comp hr

end Unified.Laplace30.MarkedGrid
