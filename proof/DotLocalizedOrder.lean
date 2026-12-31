import DotLocalizedGaussian

/-! Indicator correlations suffice for every step, including the heat penalty. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

/-- Exactly the indicator specializations of the decreasing correlation
inequality, with the corresponding first-moment integrability. -/
def OrderTests (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ s : ℝ≥0, 0 < s → ∀ p : States, Along p.1 p.2 →
    ∀ B : Set ℝ, MeasurableSet B →
    Assoc ρ f s p (amount B) (∫ x, heatOn s B x ∂gap p)

omit [IsProbabilityMeasure ρ] in
theorem OrderTests.total (ot : OrderTests ρ f) {s : ℝ≥0} (hs : 0 < s)
    {p : States} (ord : Along p.1 p.2) :
    Assoc ρ f s p (amount univ) (amount univ p) := by
  apply (ot s hs p ord _ MeasurableSet.univ).mono
  have h : heatOn s univ = fun _ => 1 := by
    ext x
    simp only [heatOn,Measure.restrict_univ,integral_heatKernel_sub (NNReal.coe_pos.mpr hs)]
  rw [h,integral_const,smul_eq_mul,mul_one,gap_mass ord]

omit [IsProbabilityMeasure ρ] in
theorem OrderTests.region (ot : OrderTests ρ f) {s : ℝ≥0} (hs : 0 < s)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) {d q : ℝ} (hd : 0 ≤ d)
    (sep : ∀ x ∈ A, ∀ y ∈ B, d ≤ |x-y|)
    (hq : 2 * Real.exp (-(d^2)/(2*(s:ℝ))) ≤ q) (u : Located A) :
    Assoc ρ f s u.p (amount B) (q * amount univ u.p) := by
  exact (ot s hs _ u.ord B hb).mono ((tail_mean hs ha hb d hd sep u).trans
    (mul_le_mul_of_nonneg_right hq (amount_nn u.ord _)))

omit [IsProbabilityMeasure ρ] in
theorem OrderTests.shell (ot : OrderTests ρ f) (t : Query) {s : ℝ≥0} (hs : 0 < s)
    {A : Set ℝ} (ha : MeasurableSet A) {R d b : ℝ} (hd : 0 ≤ d)
    (sep : ∀ x ∈ A, ∀ y ∈ annulus R, d ≤ |x-y|)
    (hq : 2 * Real.exp (-(d^2)/(2*(s:ℝ))) / t.η ≤ b) (u : Located A) :
    Assoc ρ f s u.p (inc (t.shell R)) (b * amount univ u.p) := by
  intro W mw bw rw0
  obtain ⟨hi,h⟩ := ot.region hs ha (annulus_borel _) hd sep le_rfl u W mw bw rw0
  have hp := t.pos
  have hq' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (amount_nn u.ord univ))
    (show 0 ≤ ∫ w, W (states f u.p s w).1 ∂ρ from integral_nonneg (fun _ => (bw _).1))
  simp only [Query.shell,Query.set_inc,← mul_div_assoc]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  refine le_trans ?_ hq'
  exact le_of_eq (by ring)

theorem inc_penalty {p : States} (ord : Along p.1 p.2) (ε : ℝ≥0) :
    inc (penalty ε) p ≤ ((ε:ℝ)*heatKernel 2 0) * amount univ p := by
  have hi : Integrable (heatKernel 2) (gap p) := avg_int (by norm_num) ⟨gap p,inferInstance⟩
  have h := integral_mono hi (integrable_const (heatKernel 2 0)) (heatKernel_le_at_zero
    (by norm_num : (0:ℝ) < 2))
  rw [integral_const,smul_eq_mul,gap_mass ord] at h
  simp only [inc,penalty,avg]
  rw [← gap_add ord,integral_add_measure hi (avg_int (by norm_num) _)]
  rw [mul_add,add_sub_cancel_right]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ (ε:ℝ) from ε.2)).trans_eq (by ring)

omit [IsProbabilityMeasure ρ] in
theorem Flow.penalty_assoc (h : Flow ρ f) (ot : OrderTests ρ f) {s : ℝ≥0} (hs : 0 < s)
    {p : States} (ord : Along p.1 p.2) {ε : ℝ≥0} {b : ℝ}
    (hb : (ε:ℝ) * heatKernel 2 0 ≤ b) :
    Assoc ρ f s p (inc (penalty ε)) (b * amount univ p) := by
  intro W mw bw rw0
  obtain ⟨hi,hh⟩ := ot.total hs ord W mw bw rw0
  let V := states f p s
  let U := fun w => W (V w).1 * inc (penalty ε) (V w)
  let L := fun w => W (V w).1 * amount univ (V w)
  have hb0 := (mul_nonneg ε.2 (heatKernel_nonneg _ _)).trans hb
  have mv : Measurable V := states_meas h.meas _ _
  have mu : Measurable U := (mw.comp mv.fst).mul (((penalty ε).meas.comp mv.snd).sub
    ((penalty ε).meas.comp mv.fst))
  have ht : ∀ᵐ w ∂ρ, 0 ≤ U w ∧ U w ≤ b * L w := by
    filter_upwards [h.ordered p.1 p.2 ord] with w hw
    have ho : Along (V w).1 (V w).2 := hw s
    have he := (inc_penalty ho ε).trans (mul_le_mul_of_nonneg_right hb (amount_nn ho _))
    refine ⟨mul_nonneg (bw _).1 (sub_nonneg.mpr ((penalty ε).mono ho)),?_⟩
    exact (mul_le_mul_of_nonneg_left he (bw _).1).trans_eq (mul_left_comm _ _ _)
  have iu : Integrable U ρ := by
    refine (hi.const_mul b).mono' mu.aestronglyMeasurable ?_
    filter_upwards [ht] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2
  refine ⟨iu,?_⟩
  have hn := integral_mono_ae iu (hi.const_mul b) (ht.mono (fun _ => And.right))
  rw [integral_const_mul] at hn
  exact (hn.trans (mul_le_mul_of_nonneg_left hh hb0)).trans_eq (mul_assoc _ _ _).symm

end DotIntegrals.Localized
end
