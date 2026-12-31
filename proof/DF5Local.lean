import DF5Moment
import ComparisonInputs

/-! The sign of the actual loss is available for all physical windows. The
    grid theorem below uses only the two widths and allows different starts.
    Adapted from the critical geometry estimates in ResidualClock.lean. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {Φ : FiniteMeasure ℝ → ℝ} {ν : FiniteMeasure ℝ} {b : ℝ}

theorem loss_nonneg (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : Marginal P F X k ρ Φ) (my : Marginal P F Y k ρ Φ)
    {s : ℝ} (hh : 0 < h) (hs : 400*h < s) (x : ℝ) :
    0 ≤ᵐ[P] zoomLoss P F Φ X Y k ρ h (s+2*h) x := by
  let t := s+2*h
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨_,_,w⟩ := narrow_cost px mx.cost t (t+1) ht (by linarith)
  obtain ⟨_,_,z⟩ := narrow_cost py my.cost t (t+1) ht (by linarith)
  have hl : t ∈ Icc t (t+1) := ⟨le_rfl, by linarith⟩
  have le : 402*h ≤ t := by unfold t; linarith
  have le' : h ≤ t := by linarith
  have h₀ : 0 < 402*h := by positivity
  exact (zoomDefect (observeBound px mΦ dom w hl hh le' x).1
      (observeBound py mΦ dom z hl hh le' x).1
      (observeBound px mΦ dom w hl h₀ le x).1 (observeBound py mΦ dom z hl h₀ le x).1
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (t-402*h).toNNReal hh (mx.restart _ _ x hh le) (my.restart _ _ x hh le)).2.1

theorem local_at_scales (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : Marginal P F X k ρ Φ) (my : Marginal P F Y k ρ Φ)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (clk : clockInput P F u v α γ b k E)
    (offX : offInput P X k E) (offY : offInput P Y k E)
    (rigid : rigidityInput P F Φ X Y u v γ k ρ) : localInput P F Φ X Y k ρ E := by
  intro ε he
  obtain ⟨A,hA,ca⟩ := clk
  obtain ⟨L1,p1,o1⟩ := offX ε he
  obtain ⟨L2,p2,o2⟩ := offY ε he
  let L := max L1 L2
  have hL : 0 < L := p1.trans_le (le_max_left _ _)
  have hα := zero_lt_one.trans ha
  have hγ := (one_div_pos.mpr hα).trans_le hg
  let C := kernelFactor α γ b
  have hc : 0 < C := kernelFactorPos α γ hb
  have m : 0 ≤ ∫ p, envelope C p ∂slab :=
    integral_nonneg fun p => mul_nonneg hc.le (heatKernel_nonneg _ _)
  obtain ⟨R,η,pη,small⟩ := linearThreshold hc hA m (floorWeightPositive hL) he hα
  obtain ⟨δ,pδ,comp⟩ := rigid L hL R η pη
  obtain ⟨K,hK,bound⟩ := small δ pδ
  refine ⟨K,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ca n,o1 n,o2 n,comp n] with s hs c f g r
  filter_upwards [c,f,g,r] with x cx fx gx tx
  filter_upwards [cx,fx,gx,tx,loss_nonneg px py mΦ dom mx my (scalePos n) hs x,
    residualClockBound (P := P) px.predictable py.predictable hb ha hγ hg'
      (scalePos n) k s x R] with w cw fw gw tw pd ct
  let d := zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x w
  let V := startWeight X k (scale n) s x w + startWeight Y k (scale n) s x w
  change 0 ≤ d at pd
  by_cases hit : bothBoxes L X Y k (scale n) s x w
  · exact bound _ d V _ _ ct.1 ct.2.1 pd ((startWeights hL X Y _ _ _ _ _).2 hit)
      cw ct.2.2 (tw hit)
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hK pd))
    by_cases left : inBox L1 (startState X k (scale n) s x w)
    · have miss : ¬ inBox L2 (startState Y k (scale n) s x w) :=
        fun e => hit ⟨boxMono p1 (le_max_left _ _) left,boxMono p2 (le_max_right _ _) e⟩
      refine (gw miss).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) he.le)
      rw [startWeight_eq]
      exact wideNonneg _ _
    · refine (fw left).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) he.le)
      rw [startWeight_eq]
      exact wideNonneg _ _

/-- Use only the one cap selected in the linear comparison. -/
theorem local_via_descent (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : Marginal P F X (SHEClosed.Joint.scaling α γ) ρ Φ)
    (my : Marginal P F Y (SHEClosed.Joint.scaling α γ) ρ Φ)
    (firstX : firstMomentInput P F X u) (firstY : firstMomentInput P F Y v)
    (hb : 0 < b)
    (lowX : lowInput P F X u α γ b (SHEClosed.Joint.scaling α γ))
    (lowY : lowInput P F Y v α γ b (SHEClosed.Joint.scaling α γ))
    (lin : linearInput P F X Y u v α γ b (SHEClosed.Joint.scaling α γ))
    (rig : rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling α γ) ρ) :
    localInput P F Φ X Y (SHEClosed.Joint.scaling α γ) ρ
      (sectionError P F X Y u v (SHEClosed.Joint.scaling α γ)) := by
  let k := SHEClosed.Joint.scaling α γ
  have clk : clockInput P F u v α γ b k (sectionError P F X Y u v k) :=
    clockFromSections px.predictable py.predictable ha hg hg' hb
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => EventuallyEq.rfl) lin
  obtain ⟨_,offX,offY,_⟩ := pairFromDescent ha ha' hg hg' px py firstX firstY hb lowX lowY lin rig
  exact local_at_scales px py ha hg hg' hb mΦ dom mx my clk offX offY rig

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.loss_nonneg
#print axioms CriticalGeometry.DF5.loss_nonneg
#check @CriticalGeometry.DF5.local_at_scales
#print axioms CriticalGeometry.DF5.local_at_scales
#check @CriticalGeometry.DF5.local_via_descent
#print axioms CriticalGeometry.DF5.local_via_descent
