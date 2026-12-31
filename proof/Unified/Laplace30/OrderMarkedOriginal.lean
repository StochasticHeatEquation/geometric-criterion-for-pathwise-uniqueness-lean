import Unified.Laplace30.OrderActualCutoff

/-! Direct original finite input. Each given physical family Z on the
fixed k-grid, with no hypotheses of joint measurability in its start,
can be used for comparison, both time steps and the terminal law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (zeroOutside)
open Unified.Laplace30.DualOrder.Lattice (Profile cone CutoffConclusion finiteValue
  terminalLaw forward evolution_propagate)
set_option maxHeartbeats 480000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {γ : ℝ} {N : Stable.MarkedPRM δ P F} {B : Fixed δ.val}
    {a : Admissible δ.val γ} {k : ℕ}

abbrev MarkedFamily (Ω : Type*) (k : ℕ) :=
  Lattice.Vector (domain k) → Ω → Theory11.Path (domain k)

def OnMarked (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (Z : MarkedFamily Ω k) : Prop :=
  ∀ x, 0 ≤ x → Theory11.Forever (jumpModel B a k) N (fun _ => 0) (fun _ => x) (Z x)

def onCells (Z : MarkedFamily Ω k) (x : Profile) : ℝ → Ω → Profile :=
  Theory13.DC30.cells (fun t ω => Z (vector k x) ω t)

theorem onMarked_exists (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (k : ℕ) : ∃ Z : MarkedFamily Ω k, OnMarked N B a Z := by
  obtain ⟨Y,h⟩ := marked_grids_exist N B a
  have H (x : Lattice.Vector (domain k)) : ∃ X : Ω → Theory11.Path (domain k), 0 ≤ x →
      Theory11.Forever (jumpModel B a k) N (fun _ => 0) (fun _ => x) X := by
    by_cases hx : 0 ≤ x
    · obtain ⟨X,hX,_⟩ := h k _ (Lattice.vector_mem hx)
      rw [vector_extend] at hX
      exact ⟨X,fun _ => hX⟩
    exact ⟨0,fun hx' => (hx hx').elim⟩
  choose Z hZ using H
  exact ⟨Z,hZ⟩

variable {Z : MarkedFamily Ω k} {T S : ℝ≥0}

theorem OnMarked.embed (h : OnMarked N B a Z) :
    ∃ Y, MarkedGrids N B a Y ∧ Y k = onCells Z := by
  obtain ⟨Y,hY⟩ := marked_grids_exist N B a
  refine ⟨Function.update Y k (onCells Z),?_,Function.update_self _ _ _⟩
  intro j x hx
  by_cases hj : j = k
  · subst j
    rw [Function.update_self]
    exact ⟨Z (vector k x),h _ (fun i => hx i.val i.property),rfl⟩
  rw [Function.update_of_ne hj]
  exact hY j x hx

theorem OnMarked.cutoff (h : OnMarked N B a Z)
    (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k)
    (hd : L.α = δ.val) (he : ∀ i ∈ domain k, L.e i = activity B.A k i)
    (hr : Represents L.κ B.ξ L.α γ) : CutoffConclusion P L B.ξ γ T (onCells Z) := by
  obtain ⟨Y,H,hY⟩ := h.embed
  rw [← hY]
  exact H.cutoff k T ht L hl hd he hr

theorem OnMarked.propagate (h : OnMarked N B a Z) (ht : 0 < T) (hs : 0 < S)
    (f : Start (domain k)) {x y : Profile}
    (hx : x ∈ cone (domain k)) (hy : y ∈ cone (domain k)) :
    let X := onCells Z
    let G := forward P (domain k) (mesh k) S X f.val
    ConvexOn ℝ (cone (domain k)) G ∧
    Integrable (fun z => G (X x T z.1 + X y T z.2)) (P.prod P) ∧
      Integrable (fun z => G (X (x+y) T z)) P ∧
      (∫ z, G (X x T z.1 + X y T z.2) ∂P.prod P) ≤ ∫ z, G (X (x+y) T z) ∂P := by
  obtain ⟨Y,H,hY⟩ := h.embed
  rw [← hY]
  exact evolution_propagate (mesh_pos k) B.pos a (activity_binary B.A k) ht hs
    (H.actual_evolution T k) (H.actual_evolution S k) f hx hy

theorem OnMarked.lattice_dual (h : OnMarked N B a Z) (ht : 0 < T)
    (f : Lattice.Vector (domain k)) (hf : 0 ≤ f) :
    let H := fun x => ∫ ω, Real.exp (-(mesh k) * ∑ i, f i * Z x ω T i) ∂P
    ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
      ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y) := by
  obtain ⟨Y,hY⟩ := marked_grids_exist N B a
  let H := fun x => ∫ ω, Real.exp (-(mesh k) * ∑ i, f i * Z x ω T i) ∂P
  let G := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
  have he (x : Lattice.Vector (domain k)) (hx : 0 ≤ x) : G x = H x := by
    have hm : Measurable (fun ω => Z x ω T) :=
      (((h x hx) T).adapted T).mono (F.le T) le_rfl
    have hc : Continuous (fun z : Lattice.Vector (domain k) =>
        Real.exp (-(mesh k) * ∑ i, f i * z i)) := by fun_prop
    unfold G
    rw [finiteValue,hY.law T hx (h x hx),
      integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable]
  obtain ⟨cv,mp⟩ := (hY.actual_evolution T).finite a ht k f hf
  change ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) G at cv
  change ∀ x y, 0 ≤ x → 0 ≤ y → G x * G y ≤ G (x+y) at mp
  refine ⟨⟨cv.1,?_⟩,?_⟩
  · intro x hx y hy u v hu hv huv
    have z := cv.2 hx hy hu hv huv
    rw [he x hx,he y hy,he _ (cv.1 hx hy hu hv huv)] at z
    exact z
  intro x y hx hy
  have z := mp x y hx hy
  rw [he x hx,he y hy,he _ (add_nonneg hx hy)] at z
  exact z

end Unified.Laplace30.DualOrder
