import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Pathwise bounds and read limits used by FiniteMarkRead. No stochastic
integration interface is assumed in these statements. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Group16Stop

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A pathwise second-moment estimate. The space measure need not be
finite. Finite variance is only imposed on the allowed positive marks.
The indicator is exactly the one used by Stable.markedSlice. -/
theorem mark_product_bound (τ : Measure ℝ≥0) (dy m : Measure ℝ)
    [SFinite τ] [SFinite dy] [SFinite m]
    {S : Set (ℝ≥0 × ℝ × ℝ)} {V : Set ℝ} (hv : MeasurableSet V)
    (hv2 : (∫⁻ z in V, ‖z‖ₑ ^ 2 ∂m) ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (T : ℝ≥0) (f : ℝ≥0 × ℝ → E) (hf : Measurable f) :
    (∫⁻ p, ‖(S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T).indicator
       (fun z => ‖f (z.1,z.2.1)‖ * max z.2.2 0) p‖ₑ ^ 2 ∂τ.prod (dy.prod m)) ≤
      (∫⁻ z in V, ‖z‖ₑ ^ 2 ∂m) *
      ∫⁻ p in Ioc (0 : ℝ≥0) T ×ˢ (univ : Set ℝ), ‖f p‖ₑ ^ 2 ∂τ.prod dy := by
  let μ := τ.restrict (Ioc 0 T)
  let ν := dy.restrict univ
  let ρ := m.restrict V
  let A := Ioc (0 : ℝ≥0) T ×ˢ (univ : Set ℝ) ×ˢ V
  have ha : MeasurableSet A := measurableSet_Ioc.prod (MeasurableSet.univ.prod hv)
  have he : (τ.prod dy).restrict (Ioc 0 T ×ˢ univ) = μ.prod ν :=
    (Measure.prod_restrict _ _).symm
  have he' : (τ.prod (dy.prod m)).restrict A = μ.prod (ν.prod ρ) := by
    unfold μ ν ρ
    rw [Measure.prod_restrict univ, Measure.prod_restrict]
  let g := fun p : ℝ≥0 × ℝ × ℝ => ‖p.2.2‖ₑ ^ 2 * ‖f (p.1,p.2.1)‖ₑ ^ 2
  have hle : (fun p => ‖(S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T).indicator
      (fun z => ‖f (z.1,z.2.1)‖ * max z.2.2 0) p‖ₑ ^ 2) ≤ A.indicator g := by
    intro p
    by_cases hm : p ∈ S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T
    · by_cases hz : 0 < p.2.2
      · have ht : p ∈ A := ⟨hm.2, mem_univ _, hs p hm.1 hz⟩
        apply le_of_eq
        simp only [indicator_of_mem hm, indicator_of_mem ht, max_eq_left hz.le,
          eNorm_mul, mul_pow, eNorm_norm, g]
        exact mul_comm _ _
      · simp [hm, max_eq_right (le_of_not_gt hz)]
    · simp [hm]
  have hm : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ =>
      ‖z.2‖ₑ ^ 2 * ‖f z.1‖ₑ ^ 2) :=
    (measurable_snd.eNorm.pow_const (2 : ℕ)).mul
      ((hf.comp measurable_fst).eNorm.pow_const (2 : ℕ))
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_indicator ha, he', he,
    ← (measurePreserving_prodAssoc μ ν ρ).lintegral_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding g]
  change (∫⁻ z : (ℝ≥0 × ℝ) × ℝ,
    ‖z.2‖ₑ ^ 2 * ‖f z.1‖ₑ ^ 2 ∂(μ.prod ν).prod ρ) = _
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ hv2]
  apply lintegral_congr
  intro p
  exact lintegral_mul_const (μ := ρ) (‖f p‖ₑ ^ 2)
    ((measurable_id (α := ℝ)).eNorm.pow_const (2 : ℕ))

-- The pathwise section of Stable.markedSlice, using the same (0,T] input window.
def mark_section (S : Set (ℝ≥0 × ℝ × ℝ)) (T : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ)
    (p : ℝ≥0 × ℝ × ℝ) : ℝ :=
  (S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T).indicator
    (fun z => f (z.1,z.2.1) * max z.2.2 0) p

/-- The exact local-cost integral, with a possibly different observation
time t. Pathwise MemLp suffices on the entire spatial line. -/
theorem mark_spent_lt_top (τ : Measure ℝ≥0) (dy m : Measure ℝ)
    [SFinite τ] [SFinite dy] [SFinite m]
    {S : Set (ℝ≥0 × ℝ × ℝ)} {V : Set ℝ} (hv : MeasurableSet V)
    (hv2 : (∫⁻ z in V, ‖z‖ₑ ^ 2 ∂m) ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (T : ℝ≥0) (f : ℝ≥0 × ℝ → E) (hf : Measurable f)
    (h2 : MemLp f 2 ((τ.prod dy).restrict (Ioc (0 : ℝ≥0) T ×ˢ univ))) (t : ℝ≥0) :
    let g := mark_section S T (fun q => ‖f q‖)
    (∫⁻ p in {p : ℝ≥0 × ℝ × ℝ | p.1 ≤ t}, min (‖g p‖ₑ ^ 2) ‖g p‖ₑ
        ∂τ.prod (dy.prod m)) < ∞ := by
  intro g
  have hL := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top h2.aestronglyMeasurable).mp h2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hL
  have h := (mark_product_bound τ dy m hv hv2 hs T f hf).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hv2) hL)
  refine lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self ?_) h
  intro p
  exact min_le_left _ _

section
variable [InnerProductSpace ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem mark_read_bound (S : Set (ℝ≥0 × ℝ × ℝ)) (T : ℝ≥0) (f : ℝ≥0 × ℝ → E)
    {x : E} {B : ℝ} (hx : ‖x‖ ≤ B) (p : ℝ≥0 × ℝ × ℝ) :
    |mark_section S T (fun q => ⟪x,f q⟫) p| ≤
      |B * mark_section S T (fun q => ‖f q‖) p| := by
  by_cases hz : p ∈ S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T
  · simp only [mark_section, indicator_of_mem hz, abs_mul,
      abs_of_nonneg (norm_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _))) (abs_nonneg _)
  · simp [mark_section, hz]

omit [MeasurableSpace E] [BorelSpace E] in
theorem mark_read_tendsto (S : Set (ℝ≥0 × ℝ × ℝ)) (T : ℝ≥0) (f : ℝ≥0 × ℝ → E)
    {x : E} {v : ℕ → E} (hl : Tendsto v atTop (𝓝 x)) (p : ℝ≥0 × ℝ × ℝ) :
    Tendsto (fun n => mark_section S T (fun q => ⟪v n,f q⟫) p) atTop
      (𝓝 (mark_section S T (fun q => ⟪x,f q⟫) p)) := by
  by_cases hz : p ∈ S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T
  · simp only [mark_section, indicator_of_mem hz]
    exact (hl.inner tendsto_const_nhds).mul tendsto_const_nhds
  · simp [mark_section, hz]

end

/-- Identify the limit of compensated finite-direction reads at a fixed
time by uniqueness of limits in measure. No moment of X is used. -/
theorem inner_limit_in_measure [InnerProductSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : Measurable X)
    {x : E} {v : ℕ → E} (hl : Tendsto v atTop (𝓝 x)) {J : Ω → ℝ}
    (hi : TendstoInMeasure P (fun n ω => ⟪v n,X ω⟫) atTop J) :
    J =ᵐ[P] fun ω => ⟪x,X ω⟫ := by
  refine tendstoInMeasure_ae_unique hi (tendstoInMeasure_of_tendsto_ae ?_ ?_)
  · intro n
    have hn : Measurable (fun y : E => ⟪v n,y⟫) := by fun_prop
    exact (hn.comp hX).aestronglyMeasurable
  · exact ae_of_all _ fun ω => hl.inner tendsto_const_nhds

end Unified.Group16Stop

#check Unified.Group16Stop.mark_product_bound
#print axioms Unified.Group16Stop.mark_product_bound
#check Unified.Group16Stop.mark_spent_lt_top
#print axioms Unified.Group16Stop.mark_spent_lt_top
#check Unified.Group16Stop.mark_read_bound
#print axioms Unified.Group16Stop.mark_read_bound
#check Unified.Group16Stop.mark_read_tendsto
#print axioms Unified.Group16Stop.mark_read_tendsto
#check Unified.Group16Stop.inner_limit_in_measure
#print axioms Unified.Group16Stop.inner_limit_in_measure
