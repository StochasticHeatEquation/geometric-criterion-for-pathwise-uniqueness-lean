import Unified.Theory14.Covariance
import Unified.Theory14.Grid
import Unified.Poisson

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Grid

variable {M Ω : Type} [MeasurableSpace M] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} (E : Grid M η)

omit [IsProbabilityMeasure P] in
/-- Repair all count versions simultaneously on a single null set.
The measure itself need not be finite. -/
theorem encode (N : Ω → Measure M) (C : ∀ t, Fin (E.dim t) → Ω → ℕ)
    (hc : ∀ t j, Measurable (C t j))
    (hv : ∀ t j, ∀ᵐ ω ∂P, N ω (E.cell t j) = (C t j ω : ℝ≥0∞)) :
    ∃ Z : Ω → E.Code, Measurable Z ∧ ∀ᵐ ω ∂P, ∀ t j, (Z ω).val t j = C t j ω := by
  classical
  have ae : ∀ᵐ ω ∂P, ∀ t j, N ω (E.cell t j) = (C t j ω : ℝ≥0∞) :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr (hv t)
  obtain ⟨B,hB,mB,pB⟩ := exists_measurable_superset_of_null (ae_iff.mp ae)
  let U (ω : Ω) (t : ℕ) (j : Fin (E.dim t)) := Bᶜ.indicator (C t j) ω
  have ok (ω : Ω) {r t : ℕ} (h : r ≤ t) (i : Fin (E.dim r)) :
      (∑ j ∈ E.children h i, U ω t j) = U ω r i := by
    by_cases hb : ω ∈ B
    · simp [U,hb]
    have he : ∀ s j, N ω (E.cell s j) = (C s j ω : ℝ≥0∞) :=
      of_not_not fun bad => hb (hB bad)
    have hd : PairwiseDisjoint (↑(E.children h i)) (E.cell t) :=
      fun _ _ _ _ hne => E.disj t hne
    have eq := he r i
    rw [E.partition h i, measure_biUnion_finset hd (fun j _ => E.meas t j)] at eq
    simp_rw [he t] at eq
    simp only [U, indicator_of_mem (show ω ∈ Bᶜ from hb)]
    exact_mod_cast eq
  let Z (ω : Ω) : E.Code := ⟨U ω,fun h i => ok ω h i⟩
  have hu : Measurable U := measurable_pi_iff.mpr fun t =>
    measurable_pi_iff.mpr fun j => (hc t j).indicator mB.compl
  refine ⟨Z,hu.subtype_mk,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp pB] with ω hb
  intro t j
  exact indicator_of_mem (show ω ∈ Bᶜ from hb) _

variable {a : Index} {F : Filtration ℝ≥0 m}

/-- Use the original marked random measure on the image cells. An embedding
allows removal of zero-intensity pieces without changing the driver. -/
theorem marked_code (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e)
    (G : Grid M ((intensity a).comap e)) :
    ∃ Z : Ω → G.Code, Measurable Z ∧
      (∀ᵐ ω ∂P, ∀ t j, D.N ω (e '' G.cell t j) = ((Z ω).val t j : ℝ≥0∞)) ∧
      (∀ t, iIndepFun (fun j ω => (Z ω).val t j) P) ∧
      (∀ t j, P.map (fun ω => (Z ω).val t j) =
        poissonMeasure (((intensity a).comap e) (G.cell t j)).toNNReal) := by
  let W (t) (j : Fin (G.dim t)) : Window a :=
    ⟨e '' G.cell t j, he.measurableSet_image' (G.meas t j), by
      rw [← he.comap_apply]
      exact G.finite _ _⟩
  have hv (t j) : ∀ᵐ ω ∂P, (D.N ω).comap e (G.cell t j) = (D.count (W t j) ω : ℝ≥0∞) := by
    simp_rw [he.comap_apply]
    exact D.version (W t j)
  obtain ⟨Z,hz,heq⟩ := G.encode (fun ω => (D.N ω).comap e)
    (fun t j => D.count (W t j)) (fun t j => D.measurable (W t j)) hv
  refine ⟨Z,hz,?_,?_,?_⟩
  · filter_upwards [heq,ae_all_iff.mpr fun t => ae_all_iff.mpr (hv t)] with ω h₁ h₂
    intro t j
    rw [h₁, ← h₂, he.comap_apply]
  · intro t
    have hd : Pairwise (fun i j => Disjoint (W t i).carrier (W t j).carrier) :=
      fun i j hij => disjoint_image_of_injective he.injective (G.disj t hij)
    exact (D.disjoint _ (W t) hd).congr fun j => heq.mono fun ω h => (h t j).symm
  · intro t j
    have eq : (fun ω => (Z ω).val t j) =ᵐ[P] D.count (W t j) := heq.mono fun ω h => h t j
    rw [Measure.map_congr eq, D.law, he.comap_apply]

#print axioms encode
#print axioms marked_code
end Unified.Theory14.Grid
