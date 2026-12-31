import ActualGrids14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (zeroOutside)
open Theory12.DC30 (activeSites marked_forward_actual marked_forward_on_sites)
open Unified.Laplace30.DualOrder.Lattice (Profile cone LocalForward)
open Theory14.Dual (Model)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {γ : ℝ}
    {B : Fixed δ.val} {a : Admissible δ.val γ} {Y : GridFamily Ω}

open Theory11 (Forever)
open Theory12 (sites)
open Theory12.DC30 (markedModel marked_at_vector marked_cell_data)

/-- Same PRM and same forward fields for all matching models, including
    the single-step index n = 1, without assigning a dual measure or a cutoff. -/
theorem marked_local_forward_exists (N : Stable.MarkedPRM δ P F)
    {n : ℕ} (hn : 0 < n) (A : Set ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hg : 0 ≤ γ) (hu : γ < 1) :
    ∃ X : Profile → ℝ → Ω → Profile,
      (∀ x ∈ cone (sites n), ∃ Z : Ω → Theory11.Path (sites n),
        Forever (markedModel A hn hξ hg hu.le) N (fun _ => 0)
          (fun _ => fun i => x i.val) Z ∧
        X x = Theory13.DC30.cells (fun t ω => Z ω t)) ∧
      ∀ (T : ℝ≥0) (L : Model (sites n)), L.l = 1/n → L.α = δ.val →
        (∀ i : sites n, L.e i.val = activeSites n A i) → LocalForward P F L ξ γ T X := by
  let M := markedModel A hn hξ hg hu.le
  have H (x : Profile) : ∃ V : ℝ → Ω → Profile, x ∈ cone (sites n) →
      ∃ Z : Ω → Theory11.Path (sites n),
        Forever M N (fun _ => 0) (fun _ => fun i => x i.val) Z ∧
        V = Theory13.DC30.cells (fun t ω => Z ω t) := by
    by_cases hx : x ∈ cone (sites n)
    · obtain ⟨Z,hZ,_⟩ := marked_at_vector N M (fun i => x i.val)
        (fun i => hx i.val i.property)
      exact ⟨_,fun _ => ⟨Z,hZ,rfl⟩⟩
    exact ⟨0,fun f => (hx f).elim⟩
  choose X hX using H
  refine ⟨X,hX,?_⟩
  intro T L hl hd he
  constructor
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := hX x hx
    rw [eq]
    exact (marked_cell_data (fun i => hx i.val i.property) hz T).1
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := hX x hx
    rw [eq]
    refine ae_of_all _ fun ω => ?_
    rw [(marked_cell_data (fun i => hx i.val i.property) hz T).2.2.1 ω]
    funext i
    by_cases hi : i ∈ sites n <;> simp [zeroOutside,Theory13.ext0,hi]
  · intro x hx
    obtain ⟨Z,hz,eq⟩ := hX x hx
    rw [eq,hl,hd]
    exact (marked_cell_data (fun i => hx i.val i.property) hz T).2.1.forward _ _ _ _
  · intro x hx w hw
    obtain ⟨Z,hz,eq⟩ := hX x hx
    rw [eq,hl,hd]
    exact marked_forward_on_sites hn hξ hg hu (fun i => hx i.val i.property) hz hw he T

end Unified.Laplace30.DualOrder
end
#check Unified.Laplace30.DualOrder.marked_local_forward_exists
#print axioms Unified.Laplace30.DualOrder.marked_local_forward_exists
