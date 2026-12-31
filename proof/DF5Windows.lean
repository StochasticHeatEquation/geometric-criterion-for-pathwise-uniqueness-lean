import DF5Uniform
import FirstInputs

/-! Transfer from linear comparison on an actual deterministic window.
    The proof uses the single-window estimates in OffBox and LocalComparison
    and separates the two initial measures throughout. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w
attribute [local instance] rectangleProb slabTimeProb slabSpaceProb
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {l x b A : ℝ} {ν : FiniteMeasure ℝ} {j : Driver} {Φ : FiniteMeasure ℝ → ℝ}

theorem signed_distinct (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (hh : 0 < h) (hl : 0 < l) (k x : ℝ) :
    ∀ᵐ z ∂rectangle, ∀ᵐ w ∂P,
      |P[fun a => differenceField u v k h l x a z | F l.toNNReal] w| ≤ heatField X Y k h l x w z := by
  obtain ⟨a,_,ca,ea⟩ := SHEClosed.Joint.continuous_slice px l hl
  obtain ⟨b,_,cb,eb⟩ := SHEClosed.Joint.continuous_slice py l hl
  filter_upwards [heightMean mx hh hl le_rfl k x,heightMean my hh hl le_rfl k x,
    (Measure.quasiMeasurePreserving_fst (ν := slabSpace)).ae slabPositive] with z i j p
  filter_upwards [ea,eb,i.2,j.2,condExp_sub i.1 j.1 (F l.toNNReal)] with w d e r q sub
  have v : P[fun a => differenceField u v k h l x a z | F l.toNNReal] w =
      P[fun a => zoomHeight u h k l x a z | F l.toNNReal] w -
      P[fun a => zoomHeight v h k l x a z | F l.toNNReal] w := sub
  rw [v,r,q,add_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _),
    heatField,zoomVariation _ _ hh,heatZoom _ hh p]
  exact mul_le_mul_of_nonneg_left
    (absoluteHeatDifference (ca w).measurable (cb w).measurable d e (mul_pos hh p) _) (by positivity)

theorem two_heat_bounds (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 400*h < l)
    (ax : linearWitness P F (differenceField u v k h l x) (heatField X Y k h l x)
      (rawClock u v α γ b k h l x) (l-400*h).toNNReal l.toNNReal α A) :
    ∀ᵐ w ∂P, max (P[rawError X Y u v l h k x | F (l-400*h).toNNReal] w) 0 ≤
        heatControl * mixedMoment (startState X k h l x w) ∧
      max (P[rawError X Y u v l h k x | F (l-400*h).toNNReal] w) 0 ≤
        heatControl * mixedMoment (startState Y k h l x w) := by
  have st : (l-400*h).toNNReal ≤ l.toNNReal := Real.toNNReal_mono (by linarith)
  have sp : 0 < l := lt_trans (by positivity) (show 400*h < l from hl)
  let U := differenceField u v k h l x
  let H := heatField X Y k h l x
  have sign := signed_distinct px py mx my hh sp k x
  have sx (w z) : |U w z| ≤ 2 * zoomHeight u h k l x w z + (-1) * U w z := by
    have a : 0 ≤ zoomHeight u h k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v h k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have sy (w z) : |U w z| ≤ 2 * zoomHeight v h k l x w z + 1 * U w z := by
    have a : 0 ≤ zoomHeight u h k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v h k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have e : rawError X Y u v l h k x =ᵐ[P]
      (fun w => ∫ z, boxError h x U H w z ∂rectangle) := by
    filter_upwards [(boxErrorIntegrable hh hu x ax.1 ax.2.1).prod_right_ae] with w i
    exact (integral_prod (boxError h x U H w) i).symm
  have a := individualRectangle (σ := -1) (by norm_num) st hh hu x (startMeas px k _ _ _)
    ax.1 ax.2.1 sx sign (earlyHeightMean mx hh hl k x)
  have d := individualRectangle (σ := 1) (by norm_num) st hh hu x (startMeas py k _ _ _)
    ax.1 ax.2.1 sy sign (earlyHeightMean my hh hl k x)
  filter_upwards [a,d,condExp_congr_ae (m := F (l-400*h).toNNReal) e] with w aw dw eq
  rw [eq]
  exact ⟨max_le aw (mul_nonneg heatControlPos.le (mixedNonneg _)),
    max_le dw (mul_nonneg heatControlPos.le (mixedNonneg _))⟩

theorem one_clock (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : 0 < h) (hu : h ≤ 1) (pA : 0 < A)
    (lin : linearWitness P F (differenceField u v k h l x) (heatField X Y k h l x)
      (rawClock u v α γ b k h l x) (l-400*h).toNNReal l.toNNReal α A) :
    ∀ᵐ w ∂P, max (P[rawError X Y u v l h k x | F (l-400*h).toNNReal] w) 0 ≤
      boxFactor*A * conditionalClock P F u v α γ b k h l x w ^ (1/α) := by
  obtain ⟨iu,iH,V,iv,id,iD,sign,le⟩ := lin
  have γp := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  obtain ⟨ir,pr⟩ := rawClockIntegrable (P := P) pu pv ha γp hg' hb hh k l x
  have st : (l-400*h).toNNReal ≤ l.toNNReal := Real.toNNReal_mono (by linarith)
  let U := differenceField u v k h l x
  let H := heatField X Y k h l x
  have a : rawError X Y u v l h k x =ᵐ[P]
      (fun w => ∫ z, boxError h x U H w z ∂rectangle) := by
    filter_upwards [(boxErrorIntegrable hh hu x iu iH).prod_right_ae] with w i
    exact (integral_prod (boxError h x U H w) i).symm
  have ae := condExp_congr_ae (m := F (l-400*h).toNNReal) a
  filter_upwards [ae,linearToClock st hh hu ha pA x iu iv iH id iD ir pr sign le] with w ew b
  rw [ew]
  exact b

def WindowLinear (j : Driver) (γ b : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
      Coupled j Q G γ μ ν X Y u v →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ l : ℝ, 400*h < l → ∀ x : ℝ,
        let k := SHEClosed.Joint.scaling j.order γ
        linearWitness Q G (differenceField u v k h l x) (heatField X Y k h l x)
          (rawClock u v j.order γ b k h l x) (l-400*h).toNNReal l.toNNReal j.order A

theorem jump_windows (a : Stable.Index) (γ : ℝ) : WindowLinear.{w} (.jump a) γ (cutoff a) := by
  refine ⟨Local20.errorCost (Local20.stableCost a),Local20.errorCost_pos _,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨D,hx,hy⟩ := c
  exact stable_witness hx hy hh hl x

theorem clock_windows (ha : 1 < j.order) (hg : 1/j.order ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (lin : WindowLinear.{w} j γ b) : UniformClock.{w} j γ b ρ Φ := by
  obtain ⟨A,pA,applyA⟩ := lin
  refine ⟨boxFactor*A,mul_pos boxFactorPos pA,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨px,py⟩ := coupled_paths c
  exact one_clock px.predictable py.predictable ha hg hg' hb hh hu pA (applyA c h hh hu l hl x)

theorem first_coupled [F.IsRightContinuous] [F.IsComplete P]
    (c : Coupled j P F γ μ ν X Y u v) : firstMomentInput P F X u ∧ firstMomentInput P F Y v := by
  cases j with
  | white =>
    obtain ⟨W,hx,hy⟩ := c
    exact ⟨gaussianFirst hx.weakSolution,gaussianFirst hy.weakSolution⟩
  | jump a =>
    obtain ⟨D,hx,hy⟩ := c
    exact ⟨stableFirst hx.weakSolution,stableFirst hy.weakSolution⟩

theorem heat_windows (lin : WindowLinear.{w} j γ b) :
    EveryWindow.{w} j γ b ρ Φ (fun r => max r.signed 0 ≤ heatControl * mixedMoment r.left ∧
      max r.signed 0 ≤ heatControl * mixedMoment r.right) := by
  obtain ⟨A,_,applyA⟩ := lin
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨px,py⟩ := coupled_paths c
  obtain ⟨mx,my⟩ := first_coupled c
  exact two_heat_bounds px py mx my hh hu hl (applyA c h hh hu l hl x)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.signed_distinct
#print axioms CriticalGeometry.DF5.signed_distinct
#check @CriticalGeometry.DF5.two_heat_bounds
#print axioms CriticalGeometry.DF5.two_heat_bounds
#check @CriticalGeometry.DF5.one_clock
#print axioms CriticalGeometry.DF5.one_clock
#check @CriticalGeometry.DF5.WindowLinear
#print axioms CriticalGeometry.DF5.WindowLinear
#check @CriticalGeometry.DF5.jump_windows
#print axioms CriticalGeometry.DF5.jump_windows
#check @CriticalGeometry.DF5.clock_windows
#print axioms CriticalGeometry.DF5.clock_windows
#check @CriticalGeometry.DF5.first_coupled
#print axioms CriticalGeometry.DF5.first_coupled
#check @CriticalGeometry.DF5.heat_windows
#print axioms CriticalGeometry.DF5.heat_windows
