import Unified.DotTakeover.G04Laplace.G04GridMeshR4
import Unified.DotTakeover.G04Laplace.G04SmoothL1R3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid
open Smooth

def meshLeft (T s : ℝ≥0) (n : ℕ) : ℝ≥0 := mesh T n (meshIndex T n s)
def meshRight (T s : ℝ≥0) (n : ℕ) : ℝ≥0 := mesh T n (meshIndex T n s+1)

theorem meshRight_le {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (n : ℕ) :
    meshRight T s n ≤ T := by
  have hk := (meshIndex_cell hT hs n).1
  unfold meshRight
  simpa only [mesh_end] using mesh_mono T n (Nat.succ_le_of_lt hk)

theorem mesh_left_state {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T)
    {V : ℝ≥0 → FiniteMeasure ℝ} (hc : IsCadlag V) :
    Tendsto (fun n => V (meshLeft T s n)) atTop (𝓝 (Function.leftLim V s)) :=
  (hc.tendsto_nhdsLT_leftLim s).comp (mesh_left_tendsto hT hs)

theorem mesh_left_lag {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (h : ℝ) :
    Tendsto (fun n => h+(s:ℝ)-(meshLeft T s n:ℝ)) atTop (𝓝 h) := by
  have hl := NNReal.continuous_coe.continuousAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mp (mesh_left_tendsto hT hs)).1
  have hh := (tendsto_const_nhds (x:=h+(s:ℝ))).sub hl
  simpa only [meshLeft,meshRight,Function.comp_apply,add_sub_cancel_right] using hh

theorem mesh_right_lag {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (h : ℝ) :
    Tendsto (fun n => h+(meshRight T s n:ℝ)-s) atTop (𝓝 h) := by
  have hl : Tendsto (fun n => (meshRight T s n:ℝ)) atTop (𝓝 (s:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp (mesh_right_tendsto hT hs)).1
  have hh := ((tendsto_const_nhds (x:=h)).add hl).sub (tendsto_const_nhds (x:=(s:ℝ)))
  simpa only [add_sub_cancel_right] using hh

theorem mesh_forward_pair_tendsto {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T)
    {V : ℝ≥0 → FiniteMeasure ℝ} (hc : IsCadlag V) {h : ℝ} (hh : 0 < h)
    (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => pair (h+(s:ℝ)-(meshLeft T s n:ℝ)) ν (V (meshLeft T s n))) atTop
      (𝓝 (pair h ν (Function.leftLim V s))) :=
  pair_tendsto hh (mesh_left_lag hT hs h) (tendsto_const_nhds (x:=ν)) (mesh_left_state hT hs hc)

theorem mesh_forward_profile_L1 {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T)
    {V : ℝ≥0 → FiniteMeasure ℝ} (hc : IsCadlag V) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => ∫ x, |HeatStart.evolve (V (meshLeft T s n))
      (h+(s:ℝ)-(meshLeft T s n:ℝ)) x - HeatStart.evolve (Function.leftLim V s) h x|) atTop (𝓝 0) := by
  apply evolve_L1_tendsto hh (mesh_left_lag hT hs h) _ (mesh_left_state hT hs hc)
  intro n
  have hleft := NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.1.le
  exact show 0 < h+(s:ℝ)-(meshLeft T s n:ℝ) by unfold meshLeft; linarith

/-- The reflected right edge lies on the left of the corresponding
forward time. Its closed-left convergence only needs the true càdlàg
left-current equality, which holds a.e. by the original jump-null lemma. -/
theorem mesh_reflected_tendsto {T R s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (hTR : T≤R) :
    Tendsto (fun n => R-meshRight T s n) atTop (𝓝[≤] (R-s)) := by
  have hl : Tendsto (fun n => (meshRight T s n:ℝ)) atTop (𝓝 (s:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp (mesh_right_tendsto hT hs)).1
  have hh := (tendsto_const_nhds (x:=(R:ℝ))).sub hl
  have he (n : ℕ) : ((R-meshRight T s n:ℝ≥0):ℝ) = (R:ℝ)-(meshRight T s n:ℝ) :=
    NNReal.coe_sub ((meshRight_le hT hs n).trans hTR)
  have hlim : ((R-s:ℝ≥0):ℝ) = (R:ℝ)-(s:ℝ) := NNReal.coe_sub (hs.2.trans hTR)
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,?_⟩
  · simpa only [he,hlim] using hh
  · exact Eventually.of_forall fun n => tsub_le_tsub_left (meshIndex_cell hT hs n).2.2 R

theorem mesh_reflected_state {T R s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (hTR : T≤R)
    {X : ℝ≥0 → FiniteMeasure ℝ} (hc : IsCadlag X)
    (hcont : Function.leftLim X (R-s) = X (R-s)) :
    Tendsto (fun n => X (R-meshRight T s n)) atTop (𝓝 (X (R-s))) := by
  have hleft : ContinuousWithinAt X (Iio (R-s)) (R-s) := by
    rw [ContinuousWithinAt,← hcont]
    exact hc.tendsto_nhdsLT_leftLim (R-s)
  exact (continuousWithinAt_Iio_iff_Iic.mp hleft).tendsto.comp (mesh_reflected_tendsto hT hs hTR)

theorem mesh_dual_pair_tendsto {T R s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (hTR : T≤R)
    {X : ℝ≥0 → FiniteMeasure ℝ} (hc : IsCadlag X)
    (hcont : Function.leftLim X (R-s) = X (R-s)) {h : ℝ} (hh : 0 < h)
    (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => pair (h+(meshRight T s n:ℝ)-s) ν (X (R-meshRight T s n))) atTop
      (𝓝 (pair h ν (X (R-s)))) :=
  pair_tendsto hh (mesh_right_lag hT hs h) (tendsto_const_nhds (x:=ν))
    (mesh_reflected_state hT hs hTR hc hcont)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.mesh_forward_pair_tendsto
#print axioms G04.Dual.Grid.mesh_forward_profile_L1
#print axioms G04.Dual.Grid.mesh_reflected_state
#print axioms G04.Dual.Grid.mesh_dual_pair_tendsto
