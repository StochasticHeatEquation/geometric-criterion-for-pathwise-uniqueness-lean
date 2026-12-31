import Unified.Local18.WindowLaplace
import Unified.MildDensity

/-! Dense observations control a cut for almost every time along
each càdlàg path. A jump at an unobserved deterministic endpoint
is not silently assigned its left value. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

open TopologicalSpace

def denseHeatGrid : HeatGrid :=
  ⟨fun n i => min (halfCut n) (denseSeq ℝ≥0 i),fun n i => half_le n (denseSeq ℝ≥0 i)⟩

theorem grid_left {Y : ℝ≥0 → ℝ} {s : ℝ≥0} {c : ℝ} {n : ℕ}
    (hs : 0 < s) (ht : (s:ℝ) ≤ stepTime n/2) (hy : Tendsto Y (𝓝[<] s) (𝓝 (Y s)))
    (hb : ∀ i, denseHeatGrid.time n i ≤ s → c ≤ Y (denseHeatGrid.time n i)) : c ≤ Y s := by
  by_contra! bad
  obtain ⟨w,hw,sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).mp
    (hy.eventually (gt_mem_nhds bad))
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show w < s from hw))
  have le : s ≤ halfCut n := NNReal.coe_le_coe.mp (ht.trans_eq (half_real n).symm)
  have eq : denseHeatGrid.time n i = denseSeq ℝ≥0 i := min_eq_right (hi.2.le.trans le)
  have b := hb i (eq.trans_le hi.2.le)
  rw [eq] at b
  exact (not_lt_of_ge b) (sub hi)

theorem product_left {Z : ℝ≥0 → FM} {s : ℝ≥0} (hz : Tendsto Z (𝓝[<] s) (𝓝 (Z s)))
    {f : ℝ × FM → ℝ} (hf : Continuous f) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Tendsto (fun t => f (g t,Z t)) (𝓝[<] s) (𝓝 (f (g s,Z s))) := by
  have ht : Tendsto g (𝓝[<] s) (𝓝 (g s)) := (hg.tendsto s).mono_left nhdsWithin_le_nhds
  exact (hf.tendsto (g s,Z s)).comp (ht.prodMk_nhds hz)

theorem flow_left {Z : ℝ≥0 → FM} {s : ℝ≥0} (hz : Tendsto Z (𝓝[<] s) (𝓝 (Z s)))
    (f : Probe) (r : ℝ) (b : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => (f.flow (r-((b+t:ℝ≥0):ℝ))).test (Z t))
      (𝓝[<] s) (𝓝 ((f.flow (r-((b+s:ℝ≥0):ℝ))).test (Z s))) := by
  have hct : Continuous (fun t : ℝ≥0 => r-((b+t:ℝ≥0):ℝ)) := by fun_prop
  exact product_left hz (flow_continuous f) hct

omit m in
theorem cut_bound_ae {ω : Ω} (hy : IsCadlag (fun t => X t ω))
    (a b R d j C : ℝ) (n : ℕ) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 (stepTime n/2)),
      ω ∈ cut X a b R d j C denseHeatGrid n s.toNNReal →
      backwardWindow X a b R n s.toNNReal ω ≤ barrier d j C n := by
  have h := cadlag_shift hy (startAt n)
  filter_upwards [ae_restrict_of_ae (Mild.current_eq_left h),ae_restrict_mem measurableSet_Ioc]
    with s he hs hm
  have ht : (s.toNNReal:ℝ) ≤ stepTime n/2 := by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2
  have hx := h.tendsto_nhdsLT_leftLim s.toNNReal
  rw [← he] at hx
  let f := testWindow a b R n (show 0 < (1:ℝ) by norm_num)
  let Y := fun t : ℝ≥0 => (f.flow (windowPole n-((startAt n+t:ℝ≥0):ℝ))).test
    (X (startAt n+t) ω)
  have hy' : Tendsto Y (𝓝[<] s.toNNReal) (𝓝 (Y s.toNNReal)) :=
    flow_left hx f (windowPole n) (startAt n)
  have eq (t : ℝ≥0) (hb : t ≤ s.toNNReal) :
      Y t = Real.exp (-backwardWindow X a b R n t ω) := by
    have ht' := (NNReal.coe_le_coe.mpr hb).trans ht
    have e := test_window X a b R n (show 0 < (1:ℝ) by norm_num) ht' ω
    rw [start_index n ht',one_mul] at e
    exact e
  obtain ⟨k,hk⟩ := mem_iUnion.mp hm.2
  have e := grid_left (n := n) (c := Real.exp (-barrier d j C n))
    (Real.toNNReal_pos.mpr hs.1) ht hy' (by
      intro i hi
      have g := mem_iInter.mp hk i hi
      rw [eq _ hi,Real.exp_le_exp,neg_le_neg_iff]
      exact g.trans (sub_le_self _ (lag_mem k).1.le))
  rwa [eq _ le_rfl,Real.exp_le_exp,neg_le_neg_iff] at e

end Unified.Local18
