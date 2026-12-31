import SHEUnified.R3.SquareReward

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {Ω : Type} {D : Finset ℤ} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {S q : ℝ≥0 × Ω → ℝ} {N : Ω → Measure Raw} {L : Model D}
    {T : ℝ≥0} {R B : ℝ}

/-- Keeping the pre-mass and the acceptance rate bounded suffices.
No boundedness of the mark or of the post-jump mass is used. -/
theorem square_compensate
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (hN : Unified.Theory13.HasCompensator P F (dt T) (L.κ.restrict (Ici L.ε)) N)
    (hs : Measurable[F.predictable] S) (hq : Measurable[F.predictable] q)
    (hsb : ∀ p, 0 ≤ S p ∧ S p ≤ R) (hqb : ∀ p, 0 ≤ q p ∧ q p ≤ B) :
    (∀ ω, Integrable (fun t => squareDebit L S q (t,ω)) (dt T)) ∧
      Integrable (squarePaid L N S q) P ∧ Integrable (squareDue L T S q) P ∧
      (∫ ω, squarePaid L N S q ω ∂P) = ∫ ω, squareDue L T S q ω ∂P := by
  let d := squareDebit L S q
  let b := (2 * R * cutFirst L + cutSecond L) * B
  have hm : Measurable d :=
    (debit_pred L hs hq).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hb (p) : 0 ≤ d p ∧ d p ≤ b := debit_bound L hsb hqb p
  have hi (ω : Ω) : Integrable (fun t => d (t,ω)) (dt T) := by
    refine (integrable_const (μ := dt T) b).mono'
      (hm.comp measurable_prodMk_right).aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (hb (t,ω)).1]
    exact (hb _).2
  have hn (ω) : 0 ≤ squareDue L T S q ω := integral_nonneg fun t => (hb (t,ω)).1
  have hd : Integrable (squareDue L T S q) P := by
    refine (integrable_const (μ := P) (∫ _s, b ∂dt T)).mono'
      hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (hn ω)]
    exact integral_mono (hi ω) (integrable_const _) fun t => (hb (t,ω)).2
  obtain ⟨hraw,he⟩ := hN _ (thin_predictable hq (reward_pred L hs))
  have hmean : (∫⁻ ω, Unified.Theory13.raw N (thinTest q (squareReward L S)) ω ∂P) =
      ENNReal.ofReal (∫ ω, squareDue L T S q ω ∂P) := by
    rw [he,ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ hn)]
    refine lintegral_congr fun ω => ?_
    unfold squareDue
    rw [ofReal_integral_eq_lintegral_ofReal (hi ω) (ae_of_all _ fun t => (hb (t,ω)).1)]
    refine lintegral_congr fun t => ?_
    simp_rw [thin_axis]
    exact reward_mark_moment hκ S q (t,ω) (hsb _).1
  have hf := hmean.trans_ne ENNReal.ofReal_ne_top
  refine ⟨hi,integrable_toReal_of_lintegral_ne_top hraw hf,hd,?_⟩
  unfold squarePaid
  rw [integral_toReal hraw (ae_lt_top' hraw hf),hmean,
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end SHEUnified.R3
