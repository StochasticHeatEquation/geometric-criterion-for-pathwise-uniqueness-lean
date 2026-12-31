import DF5Local
import DF5Stable

/-! Deterministic windows.  The order of quantification in EveryWindow
    places every constant outside the choices of sample space, noise,
    both finite starts, time, spatial centre, and physical scale. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w
inductive Driver
  | white
  | jump (a : Stable.Index)

def Driver.order : Driver → ℝ
  | .white => 2
  | .jump a => a.val

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {ν : FiniteMeasure ℝ} {b A : ℝ} {Φ : FiniteMeasure ℝ → ℝ} {j : Driver}

def Coupled (j : Driver) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (γ : ℝ) (μ ν : FiniteMeasure ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  match j with
  | .white => ∃ W : WhiteNoise P F, Gaussian.Solution W γ μ X u ∧ Gaussian.Solution W γ ν Y v
  | .jump a => ∃ D : Stable.MarkedPRM a P F,
      Stable.LocalSolution D γ μ X u ∧ Stable.LocalSolution D γ ν Y v

structure Reading where
  signed : ℝ
  loss : ℝ
  clock : ℝ
  left : FiniteMeasure ℝ
  right : FiniteMeasure ℝ
  moment : ℕ → ℝ

def Reading.cost (r : Reading) := wide D₀ r.left + wide D₀ r.right
def Reading.inside (r : Reading) (L : ℝ) := inBox L r.left ∧ inBox L r.right

def readAt (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (α γ b k ρ h s x : ℝ) (w : Ω) : Reading :=
  ⟨P[rawError X Y u v s h k x | F (s-400*h).toNNReal] w,
    zoomLoss P F Φ X Y k ρ h (s+2*h) x w,
    conditionalClock P F u v α γ b k h s x w,
    startState X k h s x w, startState Y k h s x w,
    fun n => compactMoment P F u v γ k h s x n w⟩

def EveryWindow (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ)
    (pred : Reading → Prop) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
    Coupled j Q G γ μ ν X Y u v →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 400*h < s → ∀ x : ℝ,
      ∀ᵐ w ∂Q, pred (readAt Q G Φ X Y u v j.order γ b (SHEClosed.Joint.scaling j.order γ) ρ h s x w)

def UniformOff (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    EveryWindow.{w} j γ b ρ Φ (fun r => ¬ r.inside L → max r.signed 0 ≤ ε * r.cost)

def UniformRigid (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    EveryWindow.{w} j γ b ρ Φ (fun r => r.inside L → r.loss ≤ δ → r.moment n ≤ η)

def UniformClock (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    EveryWindow.{w} j γ b ρ Φ (fun r => max r.signed 0 ≤ A * r.clock ^ (1/j.order))

def UniformLocal (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  EveryWindow.{w} j γ b ρ Φ (fun r => 0 ≤ r.loss) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
      EveryWindow.{w} j γ b ρ Φ (fun r => max r.signed 0 ≤ ε * r.cost + K * r.loss)

section
variable [F.IsRightContinuous] [F.IsComplete P]

theorem coupled_paths (c : Coupled j P F γ μ ν X Y u v) :
    Paths.PathData P F j.order μ X u ∧ Paths.PathData P F j.order ν Y v := by
  cases j with
  | white =>
    obtain ⟨W,hx,hy⟩ := c
    exact ⟨hx.paths,hy.paths⟩
  | jump a =>
    obtain ⟨D,hx,hy⟩ := c
    exact ⟨hx.paths,hy.paths⟩

theorem uniform_grid (out : UniformLocal.{w} j γ b ρ Φ) (c : Coupled j P F γ μ ν X Y u v) :
    localInput P F Φ X Y (SHEClosed.Joint.scaling j.order γ) ρ
      (sectionError P F X Y u v (SHEClosed.Joint.scaling j.order γ)) := by
  intro ε he
  obtain ⟨K,_,bd⟩ := out.2 ε he
  refine ⟨K,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  refine ae_of_all _ fun x => ?_
  have hu : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  filter_upwards [bd c _ (scalePos n) hu s hs x] with w hw
  rw [startWeight_eq,startWeight_eq]
  exact hw
end

theorem uniform_local (ha : 1 < j.order) (hg : 1/j.order ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (sign : EveryWindow.{w} j γ b ρ Φ (fun r => 0 ≤ r.loss))
    (clk : UniformClock.{w} j γ b ρ Φ) (off : UniformOff.{w} j γ b ρ Φ)
    (rig : UniformRigid.{w} j γ b ρ Φ) : UniformLocal.{w} j γ b ρ Φ := by
  refine ⟨sign,?_⟩
  intro ε he
  obtain ⟨A,pA,clock⟩ := clk
  obtain ⟨L,pL,out⟩ := off ε he
  have hα := zero_lt_one.trans ha
  have hγ := (one_div_pos.mpr hα).trans_le hg
  let C := kernelFactor j.order γ b
  have hc : 0 < C := kernelFactorPos j.order γ hb
  have hm : 0 ≤ ∫ p, envelope C p ∂slab :=
    integral_nonneg fun p => mul_nonneg hc.le (heatKernel_nonneg _ _)
  obtain ⟨n,η,pη,tune⟩ := linearThreshold hc pA hm (floorWeightPositive pL) he hα
  obtain ⟨δ,pδ,inside⟩ := rig L pL n η pη
  obtain ⟨K,pK,bd⟩ := tune δ pδ
  refine ⟨K,pK,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu s hs x
  obtain ⟨px,py⟩ := coupled_paths c
  let k := SHEClosed.Joint.scaling j.order γ
  filter_upwards [clock c h hh hu s hs x,out c h hh hu s hs x,
    inside c h hh hu s hs x,sign c h hh hu s hs x,
    residualClockBound (P := Q) px.predictable py.predictable hb ha hγ hg' hh k s x n]
    with w cw ow iw pw rw'
  let z := readAt Q G Φ X Y u v j.order γ b k ρ h s x w
  by_cases hit : z.inside L
  · have low : floorWeight L ≤ z.cost :=
      (floorWeightBound pL hit.1).trans (le_add_of_nonneg_right (wideNonneg _ _))
    exact bd z.clock z.loss z.cost (max z.signed 0) (z.moment n) rw'.1 rw'.2.1
      pw low cw rw'.2.2 (iw hit)
  · exact (ow hit).trans (le_add_of_nonneg_right (mul_nonneg pK pw))

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.Coupled
#print axioms CriticalGeometry.DF5.Coupled
#check @CriticalGeometry.DF5.readAt
#print axioms CriticalGeometry.DF5.readAt
#check @CriticalGeometry.DF5.EveryWindow
#print axioms CriticalGeometry.DF5.EveryWindow
#check @CriticalGeometry.DF5.UniformOff
#print axioms CriticalGeometry.DF5.UniformOff
#check @CriticalGeometry.DF5.UniformRigid
#print axioms CriticalGeometry.DF5.UniformRigid
#check @CriticalGeometry.DF5.UniformClock
#print axioms CriticalGeometry.DF5.UniformClock
#check @CriticalGeometry.DF5.UniformLocal
#print axioms CriticalGeometry.DF5.UniformLocal
#check @CriticalGeometry.DF5.coupled_paths
#print axioms CriticalGeometry.DF5.coupled_paths
#check @CriticalGeometry.DF5.uniform_grid
#print axioms CriticalGeometry.DF5.uniform_grid
#check @CriticalGeometry.DF5.uniform_local
#print axioms CriticalGeometry.DF5.uniform_local
