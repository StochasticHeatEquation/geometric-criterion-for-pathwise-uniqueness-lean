import Unified.Local20.WindowResidual
import Unified.Local20.StablePositive

/-! Apply the signed witness on the PRM obtained by the actual stopped
space-time-mark transformation. The forcing is the difference of powers. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {ι : Type*} [Countable ι]

def equation (D : Stable.MarkedPRM a P F) (e : HilbertBasis ι ℝ Hilbert)
    (hτ : Stopped F τ) (hh : 0 < h) (γ k x : ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) :=
  let U := zoom u h k τ x
  let V := zoom v h k τ x
  let σ := signed X Y τ h k x
  ∃ M, Tail.Jump e (unitPRM D hτ hh x) (driver (powerDiff γ U V)) 0 1 univ M ∧
    Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) M (U-V)

def result {Ω : Type*} (G T : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (a : Stable.Index)
    (γ B k x : ℝ) (h : ℝ≥0) (τ : Ω → ℝ≥0) :=
  witness G T P (zoom u h k τ x - zoom v h k τ x)
    (variationHeat (signed X Y τ h k x)) (rawClock u v a.val γ B k h (fun ω => τ ω) x)
    a.val (errorCost (stableCost a))

theorem stopped_witness {e : HilbertBasis ι ℝ Hilbert}
    (px : Stable.LocalSolution D γ μ X u) (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (hG : G ≤ hτ.measurableSpace)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a))
    (ix : Mass P X τ) (iy : Mass P Y τ)
    (iu : FiniteWeighted P 2 (zoom u h k τ x - zoom v h k τ x))
    (he : equation D e hτ hh γ k x X Y u v) :
    result G hτ.measurableSpace P X Y u v a γ B k x h τ := by
  have hu := zoom_meas px.paths.predictable h k τ x
  have hv := zoom_meas py.paths.predictable h k τ x
  have pu := zoom_pred hτ hh px.paths.predictable k x
  have pv := zoom_pred hτ hh py.paths.predictable k x
  have nu := zoom_nn u hh k τ x
  have nv := zoom_nn v hh k τ x
  have ha := zero_lt_one.trans a.property.1
  have hg := (one_div_pos.mpr ha).trans_le px.admissible.1
  obtain ⟨ht,hs,hi⟩ := stopped_data hτ hh k x px.paths py.paths ix iy
  have hb := coeff_bound (P := P) hu hv nu nv hg px.admissible.2 hB hsmall
  have ir := rem_finite (P := P) pu pv hu hv nu nv a.property.1 hg px.admissible.2 hB
  obtain ⟨M,j,hm⟩ := he
  unfold result
  rw [← unit_zero hτ hh,← clock_eq]
  have hg0 : G ≤ unitF hτ hh 0 := by rw [unit_zero]; exact hG
  refine jump_signed_witness_prm (e := e) (D := unitPRM D hτ hh x)
    hg0 ht hs hi hb (coeff_pred pu pv γ B) (pred_sub pu pv)
    iu ir ?_ hm ?_
  · simp only [zoom,forcing_eq]
    exact power_pred pu pv γ
  · simp only [zoom,forcing_eq]
    exact j

end Unified.Local20.Window

#check Unified.Local20.Window.stopped_witness
#print axioms Unified.Local20.Window.stopped_witness
