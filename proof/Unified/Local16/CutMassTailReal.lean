import Unified.Local16.CutMassTailConditional

/-! Literal real conditional probability as well as the nonnegative
conditional expectation used in the accepted mass-moment certificate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {r : ℝ≥0} {E : Set Ω}

theorem cond_probability_real (hE : MeasurableSet E) :
    (fun w => ENNReal.ofReal (Q[E.indicator (fun _ => (1:ℝ)) | F r] w)) =ᵐ[Q]
      condLExp (F r) Q (E.indicator (fun _ => (1:ℝ≥0∞))) := by
  let f := E.indicator (fun _ => (1:ℝ))
  have i : Integrable f Q := (integrable_const _).indicator hE
  have p : 0 ≤ᵐ[Q] f := ae_of_all _ fun w => indicator_nonneg (fun _ _ => zero_le_one) _
  have e : (fun w => ENNReal.ofReal (f w)) = E.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext w
    by_cases hw : w ∈ E <;> simp [f,hw]
  apply ae_eq_condLExp (F.le r) Q _ stronglyMeasurable_condExp.measurable.ennreal_ofReal
  intro S hS
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
    (ae_restrict_of_ae (condExp_nonneg (m := F r) p)),
    setIntegral_condExp (F.le r) i hS,
    ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_restrict_of_ae p)]
  exact congrArg (fun g => ∫⁻ w in S, g w ∂Q) e

variable {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Paths.Process Ω} {q B K d : ℝ} {L : ℝ≥0∞}

theorem cut_mass_tail_real (hm : Martingale (ratio X Y d) F P)
    (hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ ratio X Y d t w) (hi : ∀ᵐ w ∂P, ratio X Y d 0 w = 1)
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w))
    (hr : r ≤ 2) (hK : 0 < K) (hd : 0 < d) (hq : 1 < q) (hL : L ≠ ∞)
    (mom : ∀ᵐ w ∂P, massDifference X Y w r ≤ B →
      condLExp (F r) P (SHEUnified.Group11.WeakCut.target X Y r q) w ≤ L) :
    ∀ᵐ w ∂Bias.law P (ratio X Y d) 2, w ∈ massCap X Y r B →
      (Bias.law P (ratio X Y d) 2)[(massExceeds X Y r 2 K).indicator
        (fun _ => (1:ℝ)) | F r] w ≤ 2*L.toReal*K^(1-q) := by
  let Q := Bias.law P (ratio X Y d) 2
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨E,em,eread⟩ := massExceeds_countable ad cad hr
  have me := F.le 2 _ em
  have sameReal : (massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ)) =ᵐ[Q]
      E.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [eread.filter_mono ac.ae_le] with w hw
    by_cases hx : w ∈ massExceeds X Y r 2 K
    · simp [hx,hw.mp hx]
    · have hy : w ∉ E := fun ht => hx (hw.mpr ht)
      simp [hx,hy]
  have sameENN : (massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ≥0∞)) =ᵐ[Q]
      E.indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [eread.filter_mono ac.ae_le] with w hw
    by_cases hx : w ∈ massExceeds X Y r 2 K
    · simp [hx,hw.mp hx]
    · have hy : w ∉ E := fun ht => hx (hw.mpr ht)
      simp [hx,hy]
  have h := cut_mass_tail_conditional hm hn hi ad cad hr hK hd hq mom
  have ec := cond_probability_real (Q := Q) (F := F) (r := r) me
  filter_upwards [h,ec,condExp_congr_ae (m := F r) sameReal,
    condLExp_congr_ae (mΩ := F r) sameENN] with w hw eq eqr eqe cap
  have hbound := hw cap
  rw [eqe,← eq] at hbound
  rw [eqr]
  have er : ENNReal.ofReal (2*K^(1-q))*L = ENNReal.ofReal (2*L.toReal*K^(1-q)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hL]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [er] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

end Unified.Local16
#print axioms Unified.Local16.cut_mass_tail_real
