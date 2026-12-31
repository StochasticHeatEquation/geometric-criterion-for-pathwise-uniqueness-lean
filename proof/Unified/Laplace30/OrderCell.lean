import Unified.Laplace30.OrderSmall
import Unified.Laplace30.OrderCompare
import CellContinuum

/-! Direct use of L22's finite sign inequality and one-system formulas. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12.DC30 (Grids Tests CellSign continuum_of_cells)
open SHEUnified.R3 (Start)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {α γ : ℝ} {b : Fixed α} {Y : GridFamily Ω}
    {U : State → Paths.Process Ω}

def gridAt (Y : GridFamily Ω) (T : ℝ≥0) (μ : State) : Grids Ω :=
  fun k ω => vector k (Y k (start k μ) T ω)

def GridEvolution (P : Measure Ω) (b : Fixed α) (γ : ℝ) (T : ℝ≥0) (Y : GridFamily Ω) :=
  ∀ k, Lattice.Evolution P (domain k) (mesh k) b.ξ γ α (activity b.A k) T (Y k)

def DualSystems (b : Fixed α) (a : Admissible α γ) (T : ℝ≥0) :=
  ∀ k (f : Start (domain k)) n, Lattice.DualDynkin
    (Lattice.model (represents_kappa b.pos a.lower a.upper a.power a.sub)
      (mesh_pos k) a.lower (activity b.A k) (activity_binary b.A k) n) T f

theorem GridEvolution.compare (h : GridEvolution P b γ T Y)
    (a : Admissible α γ) (ht : 0 < T) (d : DualSystems b a T) :
    GridComparison P b a.lower a.upper a.power a.sub T Y := by
  intro k f n
  exact Lattice.comparison_of_dynamics a.upper b.pos a.power a.sub ht
    (represents_kappa b.pos a.lower a.upper a.power a.sub) (h k) f (d k f n)

omit [IsProbabilityMeasure P] in
theorem GridEvolution.pass (h : GridEvolution P b γ T Y)
    (p : ∀ μ : State, Tests P (gridAt Y T μ) (U μ T)) :
    GridPass P U T Y := by
  refine ⟨fun k x hx => ((h k).law x hx).positive,?_,p⟩
  intro μ k
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
    (((h k).law _ (start_nonneg k μ)).obs T ⟨T.coe_nonneg,le_rfl⟩)

structure CellPair (P : Measure Ω) (T : ℝ≥0) (Y : GridFamily Ω) (μ ν : State) : Prop where
  order : ∀ k, ∀ᵐ ω ∂P, gridAt Y T μ k ω ≤ gridAt Y T (μ+ν) k ω
  sign : ∀ k, CellSign P ν.toMeasure T (gridAt Y T (μ+ν) k) (gridAt Y T μ k)
  integrable : ∀ (g : ℝ →ᵇ ℝ) (k : ℕ), Integrable (fun ω =>
    Theory12.increment g (terminal Y T (μ+ν) k ω) (terminal Y T μ k ω)) P

theorem GridPass.continuous (h : GridPass P U T Y) (ht : 0 < T)
    {μ ν : State} (pair : CellPair P T Y μ ν) :
    ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  intro g hg ψ hψ hd
  have ho (k) : ∀ᵐ ω ∂P, (∀ i, 0 ≤ gridAt Y T μ k ω i) ∧
      gridAt Y T μ k ω ≤ gridAt Y T (μ+ν) k ω := by
    filter_upwards [h.positive k _ (start_nonneg k μ) T ⟨T.coe_nonneg,le_rfl⟩,
      pair.order k] with ω hp hw
    exact ⟨fun i => hp i.val i.property,hw⟩
  exact (continuum_of_cells (X:=gridAt Y T (μ+ν)) (Y:=gridAt Y T μ)
    (U:=U (μ+ν) T) (V:=U μ T) ν.toMeasure (NNReal.coe_pos.mpr ht)
    (h.probes (μ+ν)) (h.probes μ) (h.measurable μ) ho pair.sign
    g hg (pair.integrable g) ψ hψ (fun x y le => hd y x le)).2

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Local16.ClockRoot.Driver P F α}

theorem Physical.laplace_order (h : Physical d b γ U)
    (a : Admissible α γ) (ht : 0 < T)
    (e : GridEvolution P b γ T Y) (dual : DualSystems b a T)
    (p : ∀ μ : State, Tests P (gridAt Y T μ) (U μ T))
    (pair : ∀ μ ν, CellPair P T Y μ ν) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ μ ν : State, BorelCorrelation P T ν (U (μ+ν)) (U μ) :=
  laplace_order_proof a ht h (e.pass p) (e.compare a ht dual)
    (fun μ ν => (e.pass p).continuous ht (pair μ ν))

theorem Physical.product_dynamics (h : Physical d b γ U)
    (a : Admissible α γ) (ht : 0 < T)
    (e : GridEvolution P b γ T Y) (dual : DualSystems b a T)
    (p : ∀ μ : State, Tests P (gridAt Y T μ) (U μ T))
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ L) :
    Multiplies (value (laws P U T) f) :=
  h.product a ht (e.pass p) (e.compare a ht dual) cf hf hb

end Unified.Laplace30.DualOrder
