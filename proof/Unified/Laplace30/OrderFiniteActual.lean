import Unified.Laplace30.OrderDualDynkin
import Unified.Laplace30.OrderOccupation
import Unified.Laplace30.OrderVectors
import Unified.Laplace30.OrderLocal

/-! No dual formula is an input to these statements. The comparison uses
the original non-explosive chain at every positive cutoff. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open SHEUnified.R3 (Start)
open Unified.Theory12 (zeroOutside)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12.DC30 (Tests)
set_option maxHeartbeats 460000

namespace Lattice
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
    {α γ l ξ : ℝ} {T S : ℝ≥0} {D : Finset ℤ} {e : Profile}
    {X : Profile → ℝ → Ω → Profile} {Z : Profile → ℝ → Λ → Profile}

omit [IsProbabilityMeasure P] in
theorem Evolution.inputs (h : Evolution P D l ξ γ α e T X)
    (hl : 0 < l) (hξ : 0 < ξ) (a : Admissible α γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (ht : 0 < T) :
    Inputs P D l ξ α γ e T X := by
  refine ⟨hl,hξ,a.lower,a.upper,a.power,a.sub,he,ht,h,?_⟩
  intro f n
  exact dual_dynamics hξ a.upper a.power a.sub
    (represents_kappa hξ a.lower a.upper a.power a.sub) T f

theorem Evolution.conditions (h : Evolution P D l ξ γ α e T X)
    (hl : 0 < l) (hξ : 0 < ξ) (a : Admissible α γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (ht : 0 < T) (f : Start D) :
    Conditions D (forward P D l T X f.val) :=
  lattice_dual_of_dynamics hl hξ a.lower a.upper a.power a.sub ht e he f h
    (fun _ => dual_dynamics hξ a.upper a.power a.sub
      (represents_kappa hξ a.lower a.upper a.power a.sub) T f)

def terminalLaw (P : Measure Ω) (D : Finset ℤ) (T : ℝ≥0)
    (X : Profile → ℝ → Ω → Profile) (x : Vector D) :=
  P.map (fun ω => coords D (X (zeroOutside D x) T ω))

theorem lattice_dual (hl : 0 < l) (hξ : 0 < ξ) (a : Admissible α γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (ht : 0 < T)
    (h : Evolution P D l ξ γ α e T X) (f : Vector D) (hf : 0 ≤ f) :
    let H := finiteValue (terminalLaw P D T X) l f
    ConvexOn ℝ (Ici (0 : Vector D)) H ∧
      ∀ x y : Vector D, 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y) :=
  Conditions.finite f (h.conditions hl hξ a he ht ⟨_,vector_mem hf⟩)
    (fun _ hx => (h.obs hx).meas) (fun _ _ => rfl)

theorem evolution_propagate (hl : 0 < l) (hξ : 0 < ξ) (a : Admissible α γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (ht : 0 < T) (hs : 0 < S)
    (h : Evolution P D l ξ γ α e T X) (g : Evolution R D l ξ γ α e S Z)
    (f : Start D) {x y : Profile} (hx : x ∈ cone D) (hy : y ∈ cone D) :
    let G := forward R D l S Z f.val
    ConvexOn ℝ (cone D) G ∧
    Integrable (fun z => G (X x T z.1 + X y T z.2)) (P.prod P) ∧
      Integrable (fun z => G (X (x+y) T z)) P ∧
      (∫ z, G (X x T z.1 + X y T z.2) ∂P.prod P) ≤
        ∫ z, G (X (x+y) T z) ∂P :=
  ⟨(g.conditions hl hξ a he hs f).1,
    (h.inputs hl hξ a he ht).propagate (g.inputs hl hξ a he hs) f hx hy⟩

theorem finite_rate (hl : 0 < l) (hξ : 0 < ξ) (a : Admissible α γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (ht : 0 < T)
    (h : Evolution P D l ξ γ α e T X) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      let L := model (represents_kappa hξ a.lower a.upper a.power a.sub) hl a.lower e he n
      ∀ (f : Start D) (V W : Family L), Strong L V W → ∀ x ∈ cone D,
        |forward P D l T X f.val x - dualValue L T f V x| ≤
          4 * (T:ℝ) * l * D.card * C * ((n:ℝ)+1)^(-(α*(1-γ))) := by
  obtain ⟨C,hC,hb⟩ := power_exp_bound hl (zero_lt_one.trans a.lower)
  refine ⟨C,hC,?_⟩
  intro n L f V W hs x hx
  have hk := represents_kappa hξ a.lower a.upper a.power a.sub
  exact finite_error (L:=L) hξ a.upper a.power a.sub hk n rfl ht h hs
    (dual_dynamics hξ a.upper a.power a.sub hk T f) hC hb hx

end Lattice

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} {b : Fixed α} {T : ℝ≥0} {Y : GridFamily Ω}

theorem all_dual (b : Fixed α) (a : Admissible α γ) (T : ℝ≥0) :
    DualSystems b a T := by
  intro k f n
  exact Lattice.dual_dynamics b.pos a.upper a.power a.sub
    (represents_kappa b.pos a.lower a.upper a.power a.sub) T f

theorem GridEvolution.finite (h : GridEvolution P b γ T Y)
    (a : Admissible α γ) (ht : 0 < T) (k : ℕ)
    (f : Lattice.Vector (domain k)) (hf : 0 ≤ f) :
    let H := Lattice.finiteValue (Lattice.terminalLaw P (domain k) T (Y k)) (mesh k) f
    ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
      ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y) :=
  Lattice.lattice_dual (mesh_pos k) b.pos a (activity_binary b.A k) ht (h k) f hf

end Unified.Laplace30.DualOrder
