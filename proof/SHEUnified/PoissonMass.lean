import Unified.Theory14.SiteSupport

open MeasureTheory ProbabilityTheory Set TopologicalSpace Unified.Stable Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure E} {N : Ω → Measure E}

/-- Poisson random measure specified by its actual evaluations. Only
evaluations on measurable sets of finite intensity are used. No atom or
support representation, or standard Borel condition on Ω, is in this law. -/
structure PoissonLaw (P : Measure Ω) (μ : Measure E) (N : Ω → Measure E) : Prop where
  measurable : ∀ B, MeasurableSet B → μ B ≠ ∞ → Measurable (fun ω => N ω B)
  poisson : ∀ B, MeasurableSet B → μ B ≠ ∞ →
    P.map (fun ω => N ω B) = (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))
  increments : ∀ n (B : Fin n → Set E), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) ≠ ∞) → Pairwise (fun i j => Disjoint (B i) (B j)) →
    iIndepFun (fun i ω => N ω (B i)) P

def massCount (N : Ω → Measure E) (B : Set E) (ω : Ω) := Dual.natMass (N ω B)

def massPoints (N : Ω → Measure E) (ω : Ω) : Set E := {p | N ω {p} ≠ 0}

theorem poisson_mass_count (h : PoissonLaw P μ N) {B : Set E} (mb : MeasurableSet B)
    (fb : μ B ≠ ∞) :
    Measurable (massCount N B) ∧
    (∀ᵐ ω ∂P, N ω B = (massCount N B ω : ℝ≥0∞)) ∧
    P.map (massCount N B) = poissonMeasure (μ B).toNNReal := by
  have hm := h.measurable B mb fb
  refine ⟨Dual.measurable_natMass.comp hm,?_,?_⟩
  · have version : ∀ᵐ z ∂P.map (fun ω => N ω B), z = (Dual.natMass z : ℝ≥0∞) := by
      rw [h.poisson B mb fb]
      apply (ae_map_iff Measurable.of_discrete.aemeasurable
        (measurableSet_eq_fun measurable_id
          ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp
            Dual.measurable_natMass))).mpr
      exact ae_of_all _ fun n => by simp [Dual.natMass_cast]
    exact ae_of_ae_map hm.aemeasurable version
  · change P.map (Dual.natMass ∘ (fun ω => N ω B)) = _
    rw [← Measure.map_map Dual.measurable_natMass hm,h.poisson B mb fb,
      Measure.map_map Dual.measurable_natMass Measurable.of_discrete]
    have eq : (Dual.natMass ∘ (fun n : ℕ => (n : ℝ≥0∞))) = id := funext Dual.natMass_cast
    rw [eq,Measure.map_id]

/-- Restriction of the actual random measure, before recovering its
atoms, preserves the law including independence on all disjoint families. -/
theorem poisson_law_restrict (h : PoissonLaw P μ N) {W : Set E} (mw : MeasurableSet W) :
    PoissonLaw P (μ.restrict W) (fun ω => (N ω).restrict W) := by
  have eq (B : Set E) (mb : MeasurableSet B) :
      (fun ω => (N ω).restrict W B) = (fun ω => N ω (B ∩ W)) :=
    funext fun _ => Measure.restrict_apply mb
  constructor
  · intro B mb fb
    rw [eq B mb]
    rw [Measure.restrict_apply mb] at fb
    exact h.measurable _ (mb.inter mw) fb
  · intro B mb fb
    rw [eq B mb,Measure.restrict_apply mb]
    rw [Measure.restrict_apply mb] at fb
    exact h.poisson _ (mb.inter mw) fb
  · intro n B mb fb hd
    have he : (fun i ω => (N ω).restrict W (B i)) = (fun i ω => N ω (B i ∩ W)) :=
      funext fun i => eq (B i) (mb i)
    rw [he]
    exact h.increments n (fun i => B i ∩ W) (fun i => (mb i).inter mw)
      (fun i => by rw [← Measure.restrict_apply (mb i)]; exact fb i)
      (fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left)

/-- A finite window can be embedded in the already audited atom space.
Push forward only after restricting, so the measure of the entire input
space need never be finite. -/
theorem poisson_mass_support [StandardBorelSpace E] (h : PoissonLaw P μ N)
    (unit : ∀ᵐ ω ∂P, ∀ p, N ω {p} ≤ 1) {B : Set E} (mb : MeasurableSet B)
    (fb : μ B ≠ ∞) :
    ∀ᵐ ω ∂P, Measure.count (B ∩ massPoints N ω) = (massCount N B ω : ℝ≥0∞) := by
  let e : E → Point := fun p => (0,embeddingReal E p,0)
  have me : Measurable e :=
    measurable_const.prodMk ((measurable_embeddingReal E).prodMk measurable_const)
  have inj : Function.Injective e := fun _ _ hxy =>
    (measurableEmbedding_embeddingReal E).injective (congrArg (fun q : Point => q.2.1) hxy)
  have cut (U : countableBasis Point) :=
    (poisson_mass_count h
      ((me (isOpen_of_mem_countableBasis U.property).measurableSet).inter mb)
      (ne_top_of_le_ne_top fb (measure_mono inter_subset_right))).2.1
  filter_upwards [unit,(poisson_mass_count h mb fb).2.1,ae_all_iff.mpr cut] with ω hu hm hc
  let ν := ((N ω).restrict B).map e
  have total : ν univ = (massCount N B ω : ℝ≥0∞) := by
    unfold ν
    rw [Measure.map_apply me MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,hm]
  letI : IsFiniteMeasure ν := ⟨total.trans_lt (ENNReal.natCast_lt_top _)⟩
  have integral : ∀ U : countableBasis Point, ∃ n : ℕ, ν U.val = n := by
    intro U
    have mu := (isOpen_of_mem_countableBasis U.property).measurableSet
    unfold ν
    rw [Measure.map_apply me mu,Measure.restrict_apply (me mu)]
    exact ⟨_,hc U⟩
  have ge := MarkedPRM.unit_atoms_of_basis ν integral
  have atom (p : E) : ν {e p} = (N ω).restrict B {p} := by
    unfold ν
    have pre : e ⁻¹' {e p} = {p} := by
      ext q
      exact inj.eq_iff
    rw [Measure.map_apply me (measurableSet_singleton _),pre]
  have outside (q : Point) (hq : q ∉ range e) : ν {q} = 0 := by
    unfold ν
    rw [Measure.map_apply me (measurableSet_singleton _)]
    have empty : e ⁻¹' {q} = ∅ := eq_empty_of_forall_notMem (fun p hp => hq ⟨p,hp⟩)
    rw [empty,measure_empty]
  have le (q : Point) : ν {q} ≤ 1 := by
    by_cases hq : q ∈ range e
    · obtain ⟨p,rfl⟩ := hq
      rw [atom]
      exact (Measure.restrict_apply_le _ _).trans (hu p)
    rw [outside q hq]
    exact zero_le_one
  have exactImage : e '' (B ∩ massPoints N ω) = univ ∩ {q | 1 ≤ ν {q}} := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hpos⟩,rfl⟩
      refine ⟨mem_univ _,MarkedPRM.forall_atoms_of_ae ge _ ?_⟩
      rw [atom,Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp)]
      exact hpos
    · rintro ⟨_,hq⟩
      have pos : ν {q} ≠ 0 := (zero_lt_one.trans_le hq).ne'
      obtain ⟨p,rfl⟩ : q ∈ range e := by
        by_contra ho
        exact pos (outside q ho)
      rw [atom,Measure.restrict_apply (measurableSet_singleton _)] at pos
      have hp : p ∈ B := by
        by_contra bad
        exact pos (by simp [bad])
      rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp)] at pos
      exact ⟨p,⟨hp,pos⟩,rfl⟩
  rw [← Measure.count_injective_image inj,exactImage]
  exact (Dual.count_support MeasurableSet.univ total
    (ge.mono fun _ hp _ => hp) le).2.trans total

theorem poisson_mass_input [StandardBorelSpace E] (h : PoissonLaw P μ N)
    (unit : ∀ᵐ ω ∂P, ∀ p, N ω {p} ≤ 1) :
    Nonempty (Dual.Input P μ (massPoints N)) := by
  refine ⟨⟨massCount N,fun _ mb fb => (poisson_mass_count h mb fb).1,
    fun _ mb fb => poisson_mass_support h unit mb fb,
    fun _ mb fb => (poisson_mass_count h mb fb).2.2,?_⟩⟩
  intro n B mb fb hd
  exact (h.increments n B mb fb hd).comp (fun _ => Dual.natMass) (fun _ => Dual.measurable_natMass)

end SHEUnified
