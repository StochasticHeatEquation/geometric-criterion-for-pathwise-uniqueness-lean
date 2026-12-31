import Unified.Theory14.PoissonChain

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

/-- Geometric input only. Mark space includes time. -/
structure Grid (M : Type) [MeasurableSpace M] (η : Measure M) where
  dim : ℕ → ℕ
  cell : ∀ t, Fin (dim t) → Set M
  meas : ∀ t j, MeasurableSet (cell t j)
  disj : ∀ t, Pairwise (fun i j => Disjoint (cell t i) (cell t j))
  pos : ∀ t j, η (cell t j) ≠ 0
  finite : ∀ t j, η (cell t j) ≠ ∞
  cover : ∀ a, ∃ t j, a ∈ cell t j
  distinguish : ∀ a b, a ≠ b → ∀ᶠ t in atTop, ∀ j, a ∈ cell t j → b ∉ cell t j
  children : ∀ {r t}, r ≤ t → Fin (dim r) → Finset (Fin (dim t))
  partition : ∀ {r t} (h : r ≤ t) i, cell r i = ⋃ j ∈ children h i, cell t j

namespace Grid
variable {M : Type} [MeasurableSpace M] {η : Measure M} (E : Grid M η)

abbrev Code := {k : ∀ t, Fin (E.dim t) → ℕ //
  ∀ {r t} (h : r ≤ t) i, (∑ j ∈ E.children h i, k t j) = k r i}

def levels : Levels E.Code where
  dim := E.dim
  obs t k := k.val t
  read h v i := ∑ j ∈ E.children h i, v j
  agree h z := funext (z.property h)
  gen := by
    change MeasurableSpace.comap (fun k : E.Code => k.val)
      (@MeasurableSpace.pi ℕ (fun t => Fin (E.dim t) → ℕ) _) = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]

def cells : Levels.Cells E.levels η where
  cell := E.cell
  meas := E.meas
  disj := E.disj
  pos := E.pos
  finite := E.finite
  cover := E.cover
  distinguish := E.distinguish
  partition h i := ⟨E.children h i,E.partition h i,fun _ => rfl⟩

open Classical in
def hit (a : M) (t : ℕ) (j : Fin (E.dim t)) : ℕ := if a ∈ E.cell t j then 1 else 0

theorem hit_sum (a : M) {r t : ℕ} (h : r ≤ t) (i : Fin (E.dim r)) :
    (∑ j ∈ E.children h i, E.hit a t j) = E.hit a r i := by
  classical
  by_cases ha : a ∈ E.cell r i
  · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp ((E.partition h i) ▸ ha : a ∈ ⋃ j ∈ E.children h i, E.cell t j)
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hit,hx,ha]
    · intro b _ hne
      have hb : a ∉ E.cell t b := fun he => disjoint_left.mp (E.disj t hne) he hx
      simp [hit,hb]
  · rw [Finset.sum_eq_zero]
    · simp [hit,ha]
    · intro b hb
      have he : a ∉ E.cell t b := by
        intro hx
        apply ha
        rw [E.partition h i]
        exact mem_iUnion₂.mpr ⟨b,hb,hx⟩
      simp [hit,he]

def insert (p : E.Code × M) : E.Code :=
  ⟨fun t j => p.1.val t j + E.hit p.2 t j, by
    intro r t h i
    rw [Finset.sum_add_distrib, p.1.property h, E.hit_sum]⟩

theorem insert_meas : Measurable E.insert := by
  unfold insert
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j => ?_
  have h : Measurable fun p : E.Code × M => p.1.val t j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
      (measurable_subtypeVal.comp measurable_fst))
  exact h.add (Measurable.ite (measurable_snd (E.meas t j)) measurable_const measurable_const)

theorem insert_hit (t : ℕ) (i : Fin (E.dim t)) (p : E.Code × M) (ha : p.2 ∈ E.cell t i) :
    (E.insert p).val t = p.1.val t + (Pi.single i 1 : Fin (E.dim t) → ℕ) := by
  funext j
  change p.1.val t j + E.hit p.2 t j = p.1.val t j + (Pi.single i 1 : Fin (E.dim t) → ℕ) j
  by_cases he : j = i
  · subst j
    simp [hit,ha]
  · have hb : p.2 ∉ E.cell t j := fun hx => disjoint_left.mp (E.disj t he) hx ha
    simp [hit,hb,he]

#print axioms insert_meas
#print axioms insert_hit
end Grid
end Unified.Theory14
