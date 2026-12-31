import Unified.Theory14.DualTime

open MeasureTheory MeasurableSpace ProbabilityTheory Set Unified.Theory14
open scoped NNReal ENNReal

noncomputable section
namespace SHEUnified

/-- Two different points at a common positive time in a finite mark window. -/
private def tied {M Ω : Type} (A : Ω → Set (ℝ × M)) (B : Set M) (t : ℝ≥0) :=
  {ω | ∃ p ∈ A ω, ∃ q ∈ A ω, p ≠ q ∧ p.2 ∈ B ∧ q.2 ∈ B ∧
    0 < p.1 ∧ p.1 ≤ (t : ℝ) ∧ p.1 = q.1}

private theorem tied_null {M Ω : Type} [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {v : ℝ} {A : Ω → Set (ℝ × M)}
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (B : Set M) (mb : MeasurableSet B) (fb : η B < ∞) (t : ℝ≥0) :
    P (tied A B t) = 0 := by
  have hz : tied A B 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ω ⟨p,_,_,_,_,_,_,hp,ht,_⟩
    exact hp.not_ge ht
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  rw [← measureReal_empty (μ := P), ← hz]
  apply Unified.Stable.Laplace.bisect (L := NNReal.toReal)
    (f := fun r => P.real (tied A B r)) NNReal.continuous_coe (fun _ _ h => h)
    (show 0 ≤ t from bot_le) (η.real B ^ 2)
  intro x y _ hxy
  have hle : (x : ℝ) ≤ (y : ℝ) := hxy
  let W := Ioc (x : ℝ) (y : ℝ) ×ˢ B
  have mw : MeasurableSet W := measurableSet_Ioc.prod mb
  have bound : ((volume.restrict (Ioc 0 v)).prod η) W ≤
      ENNReal.ofReal ((y : ℝ) - x) * η B := by
    unfold W
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc, ← Real.volume_Ioc]
    exact mul_le_mul_left (measure_mono inter_subset_left) _
  have fin : ENNReal.ofReal ((y : ℝ) - x) * η B < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top fb
  have fw := (bound.trans_lt fin).ne
  have sub : tied A B x ⊆ tied A B y := by
    rintro ω ⟨p,hp,q,hq,ne,hb,hc,h0,hx,he⟩
    exact ⟨p,hp,q,hq,ne,hb,hc,h0,hx.trans hle,he⟩
  have cov : tied A B y ⊆ tied A B x ∪ {ω | 1 < Measure.count (W ∩ A ω)} := by
    rintro ω ⟨p,hp,q,hq,ne,hb,hc,h0,hy,he⟩
    by_cases hx : p.1 ≤ (x : ℝ)
    · exact Or.inl ⟨p,hp,q,hq,ne,hb,hc,h0,hx,he⟩
    right
    have ht : p.1 ∈ Ioc (x : ℝ) (y : ℝ) := ⟨lt_of_not_ge hx,hy⟩
    have ss : ({p} : Set (ℝ × M)) ∪ {q} ⊆ W ∩ A ω :=
      union_subset (singleton_subset_iff.mpr ⟨⟨ht,hb⟩,hp⟩)
        (singleton_subset_iff.mpr ⟨⟨he ▸ ht,hc⟩,hq⟩)
    refine lt_of_lt_of_le ?_ (measure_mono ss)
    rw [measure_union (disjoint_singleton.mpr ne) (measurableSet_singleton _),
      Measure.count_singleton, Measure.count_singleton]
    norm_num
  have prob := Dual.poisson_tail (I.meas W mw fw) (I.law W mw fw) (I.version W mw fw)
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono sub)), sub_le_iff_le_add, add_comm]
  refine (measureReal_mono cov).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (prob.trans ?_)))
  refine (pow_le_pow_left₀ measureReal_nonneg (ENNReal.toReal_mono fin.ne bound) 2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), measureReal_def]
  ring

/-- Time simplicity for an arbitrary sigma-finite mark measure. -/
theorem poisson_time_simple {M Ω : Type} [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {v : ℝ} {A : Ω → Set (ℝ × M)}
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    ∀ᵐ ω ∂P, InjOn Prod.fst (A ω) := by
  let Z : Set (ℝ × M) := (Ioc 0 v)ᶜ ×ˢ univ
  have mz : MeasurableSet Z := measurableSet_Ioc.compl.prod MeasurableSet.univ
  have null : ((volume.restrict (Ioc 0 v)).prod η) Z = 0 := by
    unfold Z
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  have good (n k : ℕ) := measure_eq_zero_iff_ae_notMem.mp
    (tied_null I _ (measurableSet_spanningSets η n) (measure_spanningSets_lt_top η n) (k : ℝ≥0))
  filter_upwards [I.avoid mz null, ae_all_iff.mpr fun n => ae_all_iff.mpr (good n)] with ω hs h
  intro p hp q hq he
  have ht : p.1 ∈ Ioc 0 v := by
    by_contra ho
    exact hs hp ⟨ho,mem_univ _⟩
  obtain ⟨k,hk⟩ := exists_nat_gt p.1
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets η n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨m,hm⟩ := mem_iUnion.mp (show q.2 ∈ ⋃ n, spanningSets η n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  have hpk : p.1 ≤ ((k : ℝ≥0) : ℝ) := by simpa using hk.le
  by_contra ne
  exact h (max n m) k ⟨p,hp,q,hq,ne,monotone_spanningSets _ (le_max_left n m) hn,
    monotone_spanningSets _ (le_max_right n m) hm,ht.1,hpk,he⟩

/-- On the Borel input space, the two terminal tests are positively correlated.
The timed mark includes the threshold. Only accepted points need be finite. -/
theorem poisson_chain_correlation {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {v l : ℝ} (hv : 0 < v) (hl : 0 < l)
    {A : Ω → Set (ℝ × M)} (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    {d : ℕ} (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Ω → ℝ → State d) (hm : Measurable fun ω => V ω v)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V ω v)) (fun ω => test l y (V ω v)) P := by
  refine I.path_covariance S f hv Prod.fst F hm (poisson_time_simple I) ?_ hl x y
  filter_upwards [he,hf] with ω h fin
  exact ⟨h.path fin,rfl⟩

end SHEUnified
