import Unified.Theory14.Refine
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Poisson.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Theory14

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {M : Type*} {C : Fin n → Ω → ℕ} {V : Ω → State d}

theorem poisson_full (hc : ∀ i, Measurable (C i)) (hi : iIndepFun C P)
    {r : Fin n → ℝ≥0} (hr : ∀ i, 0 < r i)
    (law : ∀ i, P.map (C i) = poissonMeasure (r i)) (k : Fin n → ℕ) :
    P.map (countVec C) {k} ≠ 0 := by
  have : ∀ i, IsProbabilityMeasure (P.map (C i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (hc i).aemeasurable).mpr inferInstance
  unfold countVec
  rw [hi.map_fun_eq_pi_map (fun i => (hc i).aemeasurable), Measure.pi_singleton]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [law]
  intro h
  have hp := poissonMeasure_real_singleton_pos (k i) (hr i)
  simp [measureReal_def, h] at hp

variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}

/-- The likelihood ratio is constant on a count atom. It disappears on
normalization, even when the auxiliary space carries an extra random mark. -/
theorem normalize_bias {K : Ω → Fin n → ℕ} (hK : Measurable K) (hV : Measurable V)
    {A : Set Ξ} {W : Ξ → State d} (hW : Measurable W)
    (k : Fin n → ℕ) (hk : P.map K {k} ≠ 0)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞)
    (bias : ∀ B : Set (State d), MeasurableSet B →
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

/-- Unconditional data from inserting a point of cell i. The factor on
the new-count event is the Poisson size bias (kᵢ + 1) / rᵢ. -/
structure InsertionLaw (P : Measure Ω) (K : Ω → Fin n → ℕ) (V : Ω → State d)
    (S : Scheme d M) (start : State d) (i : Fin n) (r : ℝ≥0) where
  Ξ : Type
  [space : MeasurableSpace Ξ]
  Q : Measure Ξ
  prob : IsProbabilityMeasure Q
  oldCount : Ξ → Fin n → ℕ
  old : Ξ → State d
  new : Ξ → State d
  mo : Measurable old
  mn : Measurable new
  original : ∀ k (B : Set (State d)), MeasurableSet B →
    Q (oldCount ⁻¹' {k} ∩ old ⁻¹' B) = P (K ⁻¹' {k} ∩ V ⁻¹' B)
  inserted : ∀ k (B : Set (State d)), MeasurableSet B →
    Q (oldCount ⁻¹' {k} ∩ new ⁻¹' B) =
      (((k i : ℝ≥0∞) + 1) / r) * P (K ⁻¹' {k + Pi.single i 1} ∩ V ⁻¹' B)
  joint : ∀ᵐ p ∂Q, ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
    old p = tail (S.run false start es) ∧ new p = tail (S.run true start es)

theorem insertion_schedule {K : Ω → Fin n → ℕ} (hK : Measurable K) (hV : Measurable V)
    {S : Scheme d M} {start : State d} {i : Fin n} {r : ℝ≥0} (hr : 0 < r)
    (full : ∀ k, P.map K {k} ≠ 0) (D : InsertionLaw P K V S start i r) (k : Fin n → ℕ) :
    Scheduled S start (condDistrib V K P k) (condDistrib V K P (k + Pi.single i 1)) := by
  let _ := D.space
  have hQ := D.prob
  let A := D.oldCount ⁻¹' {k}
  have ha : D.Q A ≠ 0 := by
    have eq : D.Q A = P.map K {k} := by
      rw [Measure.map_apply hK (measurableSet_singleton k)]
      simpa [A] using D.original k univ MeasurableSet.univ
    rw [eq]
    exact full k
  refine ⟨D.Ξ, D.space, D.Q[|A], D.old, D.new, cond_isProbabilityMeasure ha,
    D.mo, D.mn, ?_, ?_, ?_⟩
  · apply normalize_bias hK hV D.mo k (full k) one_ne_zero ENNReal.one_ne_top
    intro B hb
    rw [one_mul]
    exact D.original k B hb
  · have h0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
    exact normalize_bias hK hV D.mn _ (full _) (ENNReal.div_ne_zero.mpr ⟨by simp, ENNReal.coe_ne_top⟩)
      (ENNReal.div_ne_top (by finiteness) h0) (D.inserted k)
  · exact (show D.Q[|A] ≪ D.Q from cond_absolutelyContinuous).ae_le D.joint

/-- The terminal state can live on the original probability space.
The auxiliary insertion experiments need not be independent across cells. -/
theorem poisson_chain_of_insertion (S : Scheme d M) (start : State d)
    {l : ℝ} (hl : 0 < l) (x y : State d) (hV : Measurable V)
    (ℱ : Filtration ℕ m) (dim : ℕ → ℕ) (counts : ∀ r, Fin (dim r) → Ω → ℕ)
    (hc : ∀ r i, Measurable (counts r i)) (hi : ∀ r, iIndepFun (counts r) P)
    (he : ∀ r, ℱ r = MeasurableSpace.comap (countVec (counts r)) inferInstance)
    (hgen : Measurable[⨆ r, ℱ r] V)
    (rate : ∀ r, Fin (dim r) → ℝ≥0) (hp : ∀ r i, 0 < rate r i)
    (law : ∀ r i, P.map (counts r i) = poissonMeasure (rate r i))
    (data : ∀ r i, InsertionLaw P (countVec (counts r)) V S start i (rate r i)) :
    (∫ ω, test l x (V ω) ∂P) * (∫ ω, test l y (V ω) ∂P) ≤
      ∫ ω, test l x (V ω) * test l y (V ω) ∂P := by
  apply chain_of_schedules S start hl x y hV ℱ dim counts hc hi he hgen
  intro r k i
  exact insertion_schedule (measurable_pi_iff.mpr (hc r) : Measurable (countVec (counts r)))
    hV (hp r i) (poisson_full (hc r) (hi r) (hp r) (law r)) (data r i) k

#print axioms poisson_chain_of_insertion
#print axioms poisson_full
#print axioms insertion_schedule
end Unified.Theory14
