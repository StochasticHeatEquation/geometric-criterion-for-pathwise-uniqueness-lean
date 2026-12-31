import Unified.Theory14.Bias
import Mathlib.Probability.Moments.Covariance

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace TakeoverMP.Counts
variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {P : Measure (Measure E)} [IsProbabilityMeasure P] {ρ : Measure E} [SigmaFinite ρ]
    {n : ℕ} {D : Fin n → Set E}

def count (D : Fin n → Set E) (i : Fin n) (N : Measure E) := ⌊(N (D i)).toReal⌋₊
def addPoint (z : Measure E × E) := z.1 + Measure.dirac z.2
def point (ρ : Measure E) (D : Fin n → Set E) (i : Fin n) :=
  (ρ (D i))⁻¹ • ρ.restrict (D i)

-- Interface for the underlying PRM, independent of the two observables.
structure Cells (P : Measure (Measure E)) (ρ : Measure E) (D : Fin n → Set E) : Prop where
  sets : ∀ i, MeasurableSet (D i)
  disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  pos : ∀ i, 0 < ρ (D i)
  fin : ∀ i, ρ (D i) ≠ ∞
  mc : ∀ i, Measurable (count D i)
  indep : iIndepFun (count D) P
  law : ∀ i, P.map (count D i) = poissonMeasure (ρ (D i)).toNNReal
  edit : Measurable (@addPoint E _)
  -- Unnormalized Mecke identity on count atoms. No expectations of F or G.
  mass : ∀ i k (B : Set (Measure E)), MeasurableSet B →
    (P.prod (point ρ D i)) ((countVec (count D) ∘ Prod.fst) ⁻¹' {k} ∩ addPoint ⁻¹' B) =
    (((k i : ℝ≥0∞) + 1) / ρ (D i)) *
      P (countVec (count D) ⁻¹' {k + Pi.single i 1} ∩ B)

def mean (P : Measure (Measure E)) [IsProbabilityMeasure P] (D : Fin n → Set E)
    (F : Measure E → ℝ) (k : Fin n → ℕ) :=
  ∫ x, x ∂condDistrib F (countVec (count D)) P k

variable {F G : Measure E → ℝ} {b c : ℝ}

omit [StandardBorelSpace E] [SigmaFinite ρ] in
theorem project (H : Cells P ρ D) (m : Measurable F) (u : ∀ N, ‖F N‖ ≤ b) :
    P[F | MeasurableSpace.comap (countVec (count D)) inferInstance] =ᵐ[P]
      fun N => mean P D F (countVec (count D) N) :=
  condExp_ae_eq_integral_condDistrib
    (measurable_pi_iff.mpr H.mc : Measurable (countVec (count D)))
    m.aemeasurable (stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ))
    (Integrable.of_bound m.aestronglyMeasurable b (ae_of_all _ u))

omit [StandardBorelSpace E] in
theorem normalizeReal {V : Measure E → ℝ} {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} {K : Measure E → Fin n → ℕ} (hK : Measurable K) (hV : Measurable V)
    {A : Set Ξ} {W : Ξ → ℝ} (hW : Measurable W)
    (k : Fin n → ℕ) (hk : P.map K {k} ≠ 0)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞)
    (bias : ∀ B : Set (ℝ), MeasurableSet B →
      Q (A ∩ W ⁻¹' B) = c * P (K ⁻¹' {k} ∩ V ⁻¹' B)) :
    (Q[|A]).map W = condDistrib V K P k := by
  have mass : Q A = c * P (K ⁻¹' {k}) := by simpa using bias univ MeasurableSet.univ
  ext B hB
  rw [Measure.map_apply hW hB, cond_apply' (hW hB), mass, bias B hB,
    condDistrib_apply_of_ne_zero hK hV k hk, Measure.map_apply hK (measurableSet_singleton k),
    Measure.map_apply (hK.prodMk hV) ((measurableSet_singleton k).prod hB),
    ENNReal.mul_inv (Or.inl hc) (Or.inl hf), mul_mul_mul_comm, ENNReal.inv_mul_cancel hc hf,
    one_mul]
  rfl

omit [StandardBorelSpace E] in
theorem one (H : Cells P ρ D) (m : Measurable F) (u : ∀ N, ‖F N‖ ≤ b)
    (decr : ∀ᵐ z ∂P.prod ρ, F (addPoint z) ≤ F z.1) :
    Antitone (mean P D F) ∧ ∀ k, ‖mean P D F k‖ ≤ b := by
  let K := countVec (count D)
  have mk : Measurable K := measurable_pi_iff.mpr H.mc
  have full := poisson_full H.mc H.indep
    (fun i => ENNReal.toNNReal_pos (H.pos i).ne' (H.fin i)) H.law
  have step (k : Fin n → ℕ) (i : Fin n) :
      mean P D F (k + Pi.single i 1) ≤ mean P D F k ∧ ‖mean P D F k‖ ≤ b := by
    let Q := P.prod (point ρ D i)
    let A := (K ∘ (Prod.fst : Measure E × E → Measure E)) ⁻¹' {k}
    have : IsProbabilityMeasure (point ρ D i) := by
      constructor
      simp [point, Measure.restrict_apply, ENNReal.inv_mul_cancel (H.pos i).ne' (H.fin i)]
    have old (B : Set ℝ) (_ : MeasurableSet B) :
        Q (A ∩ (F ∘ Prod.fst) ⁻¹' B) = P (K ⁻¹' {k} ∩ F ⁻¹' B) := by
      have e : A ∩ (F ∘ Prod.fst) ⁻¹' B =
          (K ⁻¹' {k} ∩ F ⁻¹' B) ×ˢ (univ : Set E) := by ext z; simp [A]
      rw [e, Measure.prod_prod, measure_univ, mul_one]
    have ha : Q A ≠ 0 := by
      have e : Q A = P.map K {k} := by
        rw [Measure.map_apply mk (measurableSet_singleton k)]
        simpa using old univ MeasurableSet.univ
      rw [e]
      exact full k
    have : IsProbabilityMeasure (Q[|A]) := cond_isProbabilityMeasure ha
    have mo := m.comp (measurable_fst : Measurable (Prod.fst : Measure E × E → Measure E))
    have mn := m.comp H.edit
    have eo : (Q[|A]).map (F ∘ Prod.fst) = condDistrib F K P k := by
      apply normalizeReal mk m mo k (full k) one_ne_zero ENNReal.one_ne_top
      intro B hB
      rw [one_mul]
      exact old B hB
    have en : (Q[|A]).map (F ∘ addPoint) = condDistrib F K P (k + Pi.single i 1) :=
      normalizeReal mk m mn _ (full _) (ENNReal.div_ne_zero.mpr ⟨by simp, H.fin i⟩)
        (ENNReal.div_ne_top (by finiteness) (H.pos i).ne')
        (fun B hB => H.mass i k (F ⁻¹' B) (m hB))
    have ac : Q ≪ P.prod ρ := by
      apply Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.rfl)
      exact by
        intro S hS
        rw [point, smul_apply, (Measure.restrict_le_self.absolutelyContinuous hS), smul_zero]
    have key := (show Q[|A] ≪ Q from cond_absolutelyContinuous).ae_le (ac.ae_le decr)
    have io : Integrable (F ∘ Prod.fst) (Q[|A]) :=
      Integrable.of_bound mo.aestronglyMeasurable b (ae_of_all _ fun z => u _)
    have inew : Integrable (F ∘ addPoint) (Q[|A]) :=
      Integrable.of_bound mn.aestronglyMeasurable b (ae_of_all _ fun z => u _)
    unfold mean
    change (∫ x, x ∂condDistrib F K P _) ≤ (∫ x, x ∂condDistrib F K P k) ∧
      ‖∫ x, x ∂condDistrib F K P k‖ ≤ b
    rw [← eo, ← en, integral_map mo.aemeasurable (show StronglyMeasurable (fun x : ℝ => x) from stronglyMeasurable_id).aestronglyMeasurable,
      integral_map mn.aemeasurable (show StronglyMeasurable (fun x : ℝ => x) from stronglyMeasurable_id).aestronglyMeasurable]
    exact ⟨integral_mono_ae inew io key, (norm_integral_le_integral_norm _).trans
      (by simpa using integral_mono io.norm (integrable_const b) (fun z => u z.1))⟩
  refine ⟨antitone_of_increment fun k i => (step k i).1, ?_⟩
  intro k
  -- Also works for the empty count family.
  have e : (P[|K ⁻¹' {k}]).map F = condDistrib F K P k := by
    apply normalizeReal mk m m k (full k) one_ne_zero ENNReal.one_ne_top
    intros
    rw [one_mul]
  have ha : P (K ⁻¹' {k}) ≠ 0 := by
    rw [← Measure.map_apply mk (measurableSet_singleton k)]
    exact full k
  have := cond_isProbabilityMeasure ha
  have io : Integrable F (P[|K ⁻¹' {k}]) :=
    Integrable.of_bound m.aestronglyMeasurable b (ae_of_all _ u)
  change ‖∫ x, x ∂condDistrib F K P k‖ ≤ b
  rw [← e, integral_map m.aemeasurable (show StronglyMeasurable (fun x : ℝ => x) from stronglyMeasurable_id).aestronglyMeasurable]
  exact (norm_integral_le_integral_norm _).trans
    (by simpa using integral_mono io.norm (integrable_const b) u)

omit [StandardBorelSpace E] in
theorem poisson_count_means (H : Cells P ρ D)
    (mf : Measurable F) (mg : Measurable G) (bf : ∀ N, ‖F N‖ ≤ b) (bg : ∀ N, ‖G N‖ ≤ c)
    (df : ∀ᵐ z ∂P.prod ρ, F (addPoint z) ≤ F z.1)
    (dg : ∀ᵐ z ∂P.prod ρ, G (addPoint z) ≤ G z.1) :
    Antitone (mean P D F) ∧ Antitone (mean P D G) ∧
    0 ≤ covariance (mean P D F ∘ countVec (count D))
      (mean P D G ∘ countVec (count D)) P := by
  obtain ⟨af,uf⟩ := one H mf bf df
  obtain ⟨ag,ug⟩ := one H mg bg dg
  have mk : Measurable (countVec (count D)) := measurable_pi_iff.mpr H.mc
  have mem (f : (Fin n → ℕ) → ℝ) (r : ℝ) (h : ∀ k, ‖f k‖ ≤ r) :
      MemLp (f ∘ countVec (count D)) 2 P :=
    MemLp.of_bound ((measurable_of_countable f).comp mk).aestronglyMeasurable r
      (ae_of_all _ fun N => h _)
  refine ⟨af, ag, ?_⟩
  rw [covariance_eq_sub (mem _ b uf) (mem _ c ug)]
  exact sub_nonneg.mpr (independent_counts H.mc H.indep af ag uf ug)

end TakeoverMP.Counts

#print axioms TakeoverMP.Counts.poisson_count_means
#print axioms TakeoverMP.Counts.project
