import Unified.Theory14.DualArc

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

/-- Disjoint-window definition of the Poisson point process. Count versions
only matter on finite-intensity Borel windows. In particular the intensity
will not be the stable-noise intensity on the forward space. -/
structure Input {M Ω : Type} [MeasurableSpace M] [MeasurableSpace Ω]
    (P : Measure Ω) (η : Measure M) (A : Ω → Set M) where
  count : Set M → Ω → ℕ
  meas : ∀ B, MeasurableSet B → η B ≠ ∞ → Measurable (count B)
  version : ∀ B, MeasurableSet B → η B ≠ ∞ →
    ∀ᵐ ω ∂P, Measure.count (B ∩ A ω) = (count B ω : ℝ≥0∞)
  law : ∀ B, MeasurableSet B → η B ≠ ∞ → P.map (count B) = poissonMeasure (η B).toNNReal
  disj : ∀ n (B : Fin n → Set M), (∀ j, MeasurableSet (B j)) → (∀ j, η (B j) ≠ ∞) →
    Pairwise (fun i j => Disjoint (B i) (B j)) → iIndepFun (fun j => count (B j)) P

variable {M Ω : Type} [MeasurableSpace M] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Measure M} {A : Ω → Set M} (I : Input P η A)
    {d : ℕ} {v : ℝ}

include I in
theorem Input.avoid {B : Set M} (mb : MeasurableSet B) (hb : η B = 0) :
    ∀ᵐ ω ∂P, A ω ⊆ Bᶜ := by
  have hf : η B ≠ ∞ := hb ▸ ENNReal.zero_ne_top
  have hc : ∀ᵐ ω ∂P, I.count B ω = 0 := by
    apply (mem_ae_iff_prob_eq_one (I.meas B mb hf (measurableSet_singleton 0))).mpr
    rw [← Measure.map_apply (I.meas B mb hf) (measurableSet_singleton 0), I.law B mb hf,hb]
    simp [poissonMeasure_singleton]
  filter_upwards [hc,I.version B mb hf] with ω hw h
  rw [hw,Nat.cast_zero,Measure.count_eq_zero_iff] at h
  exact fun x hx hb' => (notMem_empty x) (h ▸ (show x ∈ B ∩ A ω from ⟨hb',hx⟩))

omit [IsProbabilityMeasure P] in
include I in
theorem Input.code {B : Set M} (mb : MeasurableSet B)
    (E : Grid B (η.comap Subtype.val)) :
    ∃ Z : Ω → E.Code, Measurable Z ∧
      (∀ᵐ ω ∂P, ∀ t j, Measure.count ((Subtype.val '' E.cell t j) ∩ A ω) =
        ((Z ω).val t j : ℝ≥0∞)) ∧
      (∀ t, iIndepFun (fun j ω => (Z ω).val t j) P) ∧
      (∀ t j, P.map (fun ω => (Z ω).val t j) =
        poissonMeasure ((η.comap Subtype.val) (E.cell t j)).toNNReal) := by
  have he := MeasurableEmbedding.subtypeVal mb
  let W (t : ℕ) (j : Fin (E.dim t)) := Subtype.val '' E.cell t j
  have mw (t j) : MeasurableSet (W t j) := he.measurableSet_image' (E.meas t j)
  have fw (t j) : η (W t j) ≠ ∞ := by
    unfold W
    rw [← he.comap_apply]
    exact E.finite t j
  have ver (t j) := I.version _ (mw t j) (fw t j)
  have hv (t j) : ∀ᵐ ω ∂P, ((Measure.count.restrict (A ω)).comap Subtype.val) (E.cell t j)
      = (I.count (W t j) ω : ℝ≥0∞) := by
    filter_upwards [ver t j] with ω hw
    rw [he.comap_apply,Measure.restrict_apply (mw t j)]
    exact hw
  obtain ⟨Z,hz,eq⟩ := E.encode _ _ (fun t j => I.meas _ (mw t j) (fw t j)) hv
  refine ⟨Z,hz,?_,?_,?_⟩
  · filter_upwards [eq,ae_all_iff.mpr fun t => ae_all_iff.mpr (ver t)] with ω h hw
    intro t j
    rw [h]
    exact hw t j
  · intro t
    have hd := I.disj _ (W t) (mw t) (fw t)
      (fun i j hij => disjoint_image_of_injective he.injective (E.disj t hij))
    exact hd.congr fun j => eq.mono fun _ hw => (hw t j).symm
  · intro t j
    have h : (fun ω => (Z ω).val t j) =ᵐ[P] I.count (W t j) := eq.mono fun _ hw => hw t j
    rw [Measure.map_congr h,I.law _ (mw t j) (fw t j),he.comap_apply]

theorem image_support [MeasurableSingletonClass M] {B : Set M} {C : Set B} {U : Set M}
    {n : ℕ} (h : Measure.count ((Subtype.val '' C) ∩ U) = (n : ℝ≥0∞)) :
    ((Subtype.val ⁻¹' U : Set B) ∩ C).Finite ∧
      (0 < n ↔ ∃ x ∈ (Subtype.val ⁻¹' U : Set B), x ∈ C) := by
  have fin := Measure.count_apply_lt_top.mp (h.trans_lt (ENNReal.natCast_lt_top n))
  have hit : 0 < n ↔ ((Subtype.val '' C) ∩ U).Nonempty := by
    rw [← Measure.count_ne_zero_iff,h,Nat.cast_ne_zero,Nat.pos_iff_ne_zero]
  constructor
  · exact (fin.preimage (Subtype.val_injective.injOn)).subset
      fun x hx => ⟨mem_image_of_mem _ hx.2,hx.1⟩
  · rw [hit]
    exact ⟨fun ⟨_,⟨x,hx,rfl⟩,hu⟩ => ⟨x,hu,hx⟩,
      fun ⟨x,hu,hx⟩ => ⟨x.val,mem_image_of_mem _ hx,hu⟩⟩

end Unified.Theory14.Dual
