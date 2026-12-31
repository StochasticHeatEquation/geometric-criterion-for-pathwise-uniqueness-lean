import Unified.Theory14.Chain
import Unified.Theory14.Path

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Levels

variable {Z : Type*} [MeasurableSpace Z] {M : Type} [MeasurableSpace M] {L : Levels Z}
  {η : Measure M}

/-- Deterministic geometry of a nested exhaustion. Intensity-zero pieces
may be omitted by restricting M to the common conull support. -/
structure Cells (L : Levels Z) (η : Measure M) where
  cell : ∀ r, Fin (L.dim r) → Set M
  meas : ∀ r i, MeasurableSet (cell r i)
  disj : ∀ r, Pairwise (fun i j => Disjoint (cell r i) (cell r j))
  pos : ∀ r i, η (cell r i) ≠ 0
  finite : ∀ r i, η (cell r i) ≠ ∞
  cover : ∀ a, ∃ r i, a ∈ cell r i
  distinguish : ∀ a b, a ≠ b → ∀ᶠ t in atTop, ∀ j, a ∈ cell t j → b ∉ cell t j
  partition : ∀ {r t} (h : r ≤ t) i, ∃ s : Finset (Fin (L.dim t)),
    (cell r i = ⋃ j ∈ s, cell t j) ∧ (∀ v, (∑ j ∈ s, v j) = L.read h v i)

namespace Cells
variable (E : Cells L η)

def rate (r : ℕ) (i : Fin (L.dim r)) : ℝ≥0 := (η (E.cell r i)).toNNReal

def point (r : ℕ) (i : Fin (L.dim r)) : Measure M := η[|E.cell r i]

instance point_prob (r : ℕ) (i : Fin (L.dim r)) : IsProbabilityMeasure (E.point r i) :=
  cond_isProbabilityMeasure_of_finite (E.pos r i) (E.finite r i)

theorem point_rate {r t : ℕ} {i : Fin (L.dim r)} {j : Fin (L.dim t)}
    (h : E.cell t j ⊆ E.cell r i) :
    (E.point r i).real (E.cell t j) = (E.rate t j : ℝ) / E.rate r i := by
  rw [measureReal_def, point, cond_apply' (E.meas t j), inter_eq_self_of_subset_right h,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- Later counts dominate earlier input points. Local finiteness is
only used inside one fixed cell, never for the entire mark space. -/
theorem include_sets {A B : Set M} {z w : Z}
    (loc : ∀ r i, (B ∩ E.cell r i).Finite)
    (hz : ∀ t j, 0 < L.obs t z j ↔ ∃ a ∈ A, a ∈ E.cell t j)
    (hw : ∀ t j, 0 < L.obs t w j ↔ ∃ a ∈ B, a ∈ E.cell t j)
    (h : ∀ᶠ t in atTop, L.obs t z ≤ L.obs t w) : A ⊆ B := by
  intro a ha
  by_contra bad
  obtain ⟨r,i,hi⟩ := E.cover a
  have sep : ∀ᶠ t in atTop, ∀ b ∈ B ∩ E.cell r i,
      ∀ j, a ∈ E.cell t j → b ∉ E.cell t j :=
    (eventually_all_finite (loc r i)).mpr fun b hb =>
      E.distinguish a b (fun he => bad (he.symm ▸ hb.1))
  obtain ⟨t,ht,hdom,hs⟩ := ((eventually_ge_atTop r).and (h.and sep)).exists
  obtain ⟨s,he,_⟩ := E.partition ht i
  rw [he] at hi
  obtain ⟨j,hj,haj⟩ := mem_iUnion₂.mp hi
  obtain ⟨b,hb,hbj⟩ := (hw t j).mp (((hz t j).mpr ⟨a,ha,haj⟩).trans_le (hdom j))
  exact hs b ⟨hb,he.symm ▸ mem_iUnion₂.mpr ⟨j,hj,hbj⟩⟩ j haj hbj

theorem include_points {p : Z → Set M} {z w : Z}
    (loc : ∀ r i, (p w ∩ E.cell r i).Finite)
    (hz : ∀ t j, 0 < L.obs t z j ↔ ∃ a ∈ p z, a ∈ E.cell t j)
    (hw : ∀ t j, 0 < L.obs t w j ↔ ∃ a ∈ p w, a ∈ E.cell t j)
    (h : ∀ᶠ t in atTop, L.obs t z ≤ L.obs t w) : p z ⊆ p w := by
  exact E.include_sets (z := z) (w := w) loc hz hw h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Z}

/-- Realize a split by the very same insertion map at every scale. -/
def split (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Z)
    (put : Ω × M → Z) (mp : Measurable put)
    (add : ∀ t j (p : Ω × M), p.2 ∈ E.cell t j →
      L.obs t (put p) = L.obs t (N p.1) + Pi.single j 1)
    (r : ℕ) (i : Fin (L.dim r)) : Split P (E.point r i) L N E.rate r i where
  new := put
  measurable := mp
  coarse := by
    have h : ∀ᵐ x ∂E.point r i, x ∈ E.cell r i :=
      ae_cond_of_forall_mem (E.meas r i) (fun _ hx => hx)
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae h] with p hp using add r i p hp
  pieces t h := by
    obtain ⟨s,he,hs⟩ := E.partition h i
    refine ⟨s,E.cell t,hs,fun j _ => E.meas _ _,fun _ _ _ _ h' => E.disj t h',?_,?_⟩
    · intro j hj
      apply E.point_rate
      rw [he]
      exact subset_iUnion₂_of_subset j hj (Subset.refl _)
    · have h : ∀ᵐ x ∂E.point r i, x ∈ E.cell r i :=
        ae_cond_of_forall_mem (E.meas r i) (fun _ hx => hx)
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae h] with p hp
      have hu : p.2 ∈ ⋃ j ∈ s, E.cell t j := he ▸ hp
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hu
      exact ⟨⟨j,hj,hx⟩, fun j _ hj => add t j p hj⟩

#print axioms include_points
#print axioms split
end Cells
end Unified.Theory14.Levels
