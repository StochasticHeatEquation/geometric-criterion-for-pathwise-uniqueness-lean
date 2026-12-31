import Group07.PlanePair
import Group07.K2Estimates
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

namespace PlaneNoise

variable [IsProbabilityMeasure P] (D : PlaneNoise P F k) (T : ℕ)
    (b : Scheme 2) (hk : 0 < k) (h : Admissible 2 γ)
    (hp : Paths.PredictableField F.predictable v)

/-- Compensated stochastic convolution on the given positive-time count
measure. Its elementary integral is constructed in PlaneMap. -/
def convolution : Lp (H T) 2 P :=
  (D.elementaryMap T hk).integral b hk h hp

theorem convolution_graph :
    ((scalarKernel_mem (P:=P) T b h k hp).toLp _,D.convolution T b hk h hp) ∈
      closure {q | SimpleCount P (Clock.spaceTime T) T k D.count q.1 q.2} :=
  (D.elementaryMap T hk).graph b hk h hp

/-- Both convergence statements and all common refinements use the same D.
There is no hypothesis about the solution of a stochastic equation here. -/
theorem convolution_approx :
    ∃ J : ℕ → D.cellDomain T,
      CommonGrids D T (fun i => (J i).val) (fun i => D.finiteSum T hk (J i)) ∧
      Tendsto (fun i => (J i).val) atTop (𝓝 ((scalarKernel_mem (P:=P) T b h k hp).toLp _)) ∧
      Tendsto (fun i => D.finiteSum T hk (J i)) atTop (𝓝 (D.convolution T b hk h hp)) := by
  obtain ⟨J,hJ,hY⟩ := ((D.elementaryMap T hk).extend_exists b hk h hp).choose_spec
  exact ⟨J,D.common_grids hk J,hJ,hY⟩

/-- A different approximation by bounded cells, on the given count measure,
has the very same L² limit. Pairwise common refinements are constructed. -/
theorem convolution_limit
    {J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))} {Z : ℕ → Lp (H T) 2 P}
    (hstep : ∀ j, (J j,Z j) ∈ cellGraph D T)
    (hJ : Tendsto J atTop (𝓝 ((scalarKernel_mem (P:=P) T b h k hp).toLp _))) :
    Tendsto Z atTop (𝓝 (D.convolution T b hk h hp)) := by
  let x : ℕ → D.cellDomain T := fun j => ⟨J j, Z j,hstep j⟩
  have e (j) : D.finiteSum T hk (x j) = Z j :=
    cellGraph_unique hk (D.cellValue_mem (x j)) (hstep j) rfl
  obtain ⟨Y,hY,_⟩ := count_graph_exists (N:=D.count) (T:=T) (J:=J) (Z:=Z) hk
    (fun j => (ordered_to_simple (cellGraph_ordered (hstep j)).choose_spec.choose_spec).1)
    (fun i j => (ordered_to_simple (paired_difference
      (cellGraph_paired (hstep i) (hstep j)).choose_spec.choose_spec)).1) hJ
  have hl : Tendsto (fun i => D.finiteSum T hk (x i)) atTop (𝓝 Y) :=
    hY.congr fun i => (e i).symm
  have he : D.convolution T b hk h hp = Y :=
    (D.elementaryMap T hk).extend_unique b hk h hp
      ((D.elementaryMap T hk).extend_exists b hk h hp).choose_spec ⟨x,hJ,hl⟩
  rw [he]
  exact hY

theorem convolution_probability_unique
    {J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))} {Z : ℕ → Lp (H T) 2 P}
    (hstep : ∀ j, (J j,Z j) ∈ cellGraph D T)
    (hJ : Tendsto J atTop (𝓝 ((scalarKernel_mem (P:=P) T b h k hp).toLp _)))
    {M : Ω → H T} (hM : TendstoInMeasure P (fun j ω => Z j ω) atTop M) :
    ⇑(D.convolution T b hk h hp) =ᵐ[P] M :=
  tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_Lp (D.convolution_limit T b hk h hp hstep hJ)) hM

/-- Scalar mild equation. The operation on the right was defined entirely
from the clipped predictable integrand and the original noise. -/
def MildAt (μ : FiniteMeasure ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal ω z.2 : ℝ) =
    HeatStart.evolve μ (z.1 + 1/(k:ℝ)) z.2 + D.convolution T b hk h hp ω z

theorem to_native {μ : FiniteMeasure ℝ} (hs : D.MildAt T b hk h hp μ) :
    NativeMild D μ b hk γ v T := by
  obtain ⟨J,grid,hJ,hY⟩ := D.convolution_approx T b hk h hp
  exact ⟨_,_,_,D.convolution T b hk h hp,(scalarKernel_mem (P:=P) T b h k hp).coeFn_toLp,
    grid,hJ,tendstoInMeasure_of_tendsto_Lp hY,(D.elementaryMap T hk).repr_eq b hk h hp hs⟩

end PlaneNoise

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
  (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
  (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
  (u : ∀ n, Paths.Field (Ωn n))
  (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
  (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
    (D n hn).MildAt T b (by omega : 0 < n) h (hp n hn) μ)

include hs in
/-- A count driver for both original K2 interfaces, including the full
AtomicOn witness. Only the given PRM, predictability and mild equation enter. -/
theorem plane_driver :
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u 2 b ∧ OriginalDriver Pn Fn μ γ u 2 b ∧
    ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      AtomicOn (Pn n) μ b (by omega : 0 < n) γ (u n) T ∧
      CountEquation (Pn n) (D n hn).count μ b (by omega : 0 < n) γ (u n) T := by
  have hn (n) (hn : 2 ≤ n) (T) (hT : 0 < T) :=
    (D n hn).to_native T b (by omega : 0 < n) h (hp n hn) (hs n hn T hT)
  obtain ⟨hv,dr⟩ := stage_direct_driver D μ b u hp hn
  exact ⟨hv,dr,original_direct_prm D μ b u hn,fun n hl T hT =>
    ⟨atomic_on_of_native (hp n hl) (hv n hl) (hn n hl T hT),
      native_count_equation (hp n hl) (hv n hl) (hn n hl T hT)⟩⟩

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
include hs in
theorem estimates_plane {t : ℝ} (ht : 0 ≤ t) : MarkedEstimates Pn t b γ u := by
  obtain ⟨hv,dr,_⟩ := plane_driver D μ b h u hp hs
  exact estimates_driver μ b h u ht hp hv dr

end SHEUnified.K2

#check SHEUnified.K2.PlaneNoise.convolution_graph
#print axioms SHEUnified.K2.PlaneNoise.convolution_graph
#check SHEUnified.K2.PlaneNoise.convolution_approx
#print axioms SHEUnified.K2.PlaneNoise.convolution_approx
#check SHEUnified.K2.PlaneNoise.convolution_limit
#print axioms SHEUnified.K2.PlaneNoise.convolution_limit
#check SHEUnified.K2.PlaneNoise.convolution_probability_unique
#print axioms SHEUnified.K2.PlaneNoise.convolution_probability_unique
#check SHEUnified.K2.PlaneNoise.to_native
#print axioms SHEUnified.K2.PlaneNoise.to_native
#check SHEUnified.K2.plane_driver
#print axioms SHEUnified.K2.plane_driver
#check SHEUnified.K2.estimates_plane
#print axioms SHEUnified.K2.estimates_plane
