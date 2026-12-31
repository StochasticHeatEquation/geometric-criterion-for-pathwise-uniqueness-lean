import Unified.Local16.AncestorCharge14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {Ω S : Type*} {E : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure E} [IsProbabilityMeasure ρ]

/-- Bounded real Fubini identity for the exact independent history and
shared future, including deterministic measurable past masks. -/
theorem history_integral {V : Ω → S} {N : Ω → E} (hV : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (q : S × E → ℝ) (hq : Measurable q) (C : ℝ) (hb : ∀ x, ‖q x‖ ≤ C) :
    (∫ w, q (V w,N w) ∂P) = ∫ w, ∫ z, q (V w,z) ∂ρ ∂P := by
  have hm := hi.map_prod_eq_prod_map_map hV.aemeasurable hN.measurable.aemeasurable
  rw [hN.map_eq] at hm
  have hI : Integrable q ((P.map V).prod ρ) :=
    (integrable_const C).mono' hq.aestronglyMeasurable (ae_of_all _ hb)
  have hinner : Measurable (fun v : S => ∫ z, q (v,z) ∂ρ) :=
    hq.stronglyMeasurable.integral_prod_right'.measurable
  rw [← integral_map (hV.prodMk hN.measurable).aemeasurable hq.aestronglyMeasurable,
    hm,integral_prod q hI,integral_map hV.aemeasurable hinner.aestronglyMeasurable]

variable [StandardBorelSpace E] {f : Reader E}

def readerF (ρ : Measure E) (f : Reader E) (J : Set ℝ) (ζ : ℝ) (t : ℝ≥0) (μ : FM) : ℝ :=
  ∫ z, payoff J ζ (readState f μ t z) ∂ρ

theorem readerF_payoff_integrable (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J)
    {ζ : ℝ} (hζ : 0 < ζ) (t : ℝ≥0) (μ : FM) :
    Integrable (fun z => payoff J ζ (readState f μ t z)) ρ :=
  (integrable_const (1:ℝ)).mono' ((payoff_meas hJ ζ).comp (readState_meas hf μ t)).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (payoff_bounds J hζ _).1]; exact (payoff_bounds J hζ _).2)

theorem readerF_bounds (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J)
    {ζ : ℝ} (hζ : 0 < ζ) (t : ℝ≥0) (μ : FM) :
    0 ≤ readerF ρ f J ζ t μ ∧ readerF ρ f J ζ t μ ≤ 1 := by
  constructor
  · exact integral_nonneg fun z => (payoff_bounds J hζ _).1
  · have h := integral_mono (μ:=ρ) (readerF_payoff_integrable hf hJ hζ t μ)
      (integrable_const (μ:=ρ) (1:ℝ)) (fun z => (payoff_bounds J hζ _).2)
    simpa [readerF] using h

theorem edgeWeight_abs (J : Set ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m) (p : FM × FM) :
    ‖edgeWeight J ζ m p‖ ≤ 1/m := by
  rw [Real.norm_eq_abs,edgeWeight,abs_div,abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr ⟨by linarith [(payoff_bounds J hζ p.1).1,(payoff_bounds J hζ p.2).2],
    by linarith [(payoff_bounds J hζ p.2).1,(payoff_bounds J hζ p.1).2]⟩

theorem readerCharge_integral (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J)
    {ζ m : ℝ} (hζ : 0 < ζ) (t : ℝ≥0) (p : FM × FM) :
    (∫ z, edgeWeight J ζ m (readPair f p z t) ∂ρ) =
      (readerF ρ f J ζ t p.1 - readerF ρ f J ζ t p.2)/m := by
  change (∫ z, (payoff J ζ (readState f p.1 t z)-payoff J ζ (readState f p.2 t z))/m ∂ρ) = _
  rw [integral_div,integral_sub (readerF_payoff_integrable hf hJ hζ t p.1)
    (readerF_payoff_integrable hf hJ hζ t p.2)]
  rfl

/-- Original short-Laplace input for the fixed terminal test and
duration. κ is the paper's C h^{-a}; e is its additive uniform error
o_n(m). This is the exact input, not a strengthened restart inequality. -/
def ShortInput (ρ : Measure E) (f : Reader E) (J : Set ℝ) (ζ : ℝ)
    (t : ℝ≥0) (κ e : ℝ) : Prop :=
  ∀ μ ν : FM, readerF ρ f J ζ t μ - readerF ρ f J ζ t (μ+ν) ≤
    readerF ρ f J ζ t μ * (κ * ν.toMeasure.real univ + e)

theorem readerCharge_short (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J)
    {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m) (t : ℝ≥0) {κ e : ℝ}
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (hs : ShortInput ρ f J ζ t κ e)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    (∫ z, edgeWeight J ζ m (readPair f p z t) ∂ρ) ≤
      κ/m * (gap p).toMeasure.real univ + e/m := by
  rw [readerCharge_integral hf hJ hζ t p]
  have h := hs p.1 (gap p)
  rw [gap_add p ho] at h
  have h0 : 0 ≤ κ * (gap p).toMeasure.real univ + e :=
    add_nonneg (mul_nonneg hκ measureReal_nonneg) he
  have h' := h.trans (mul_le_of_le_one_left h0 (readerF_bounds hf hJ hζ t p.1).2)
  exact (div_le_div_of_nonneg_right h' hm.le).trans_eq (by ring)

/-- Actual event-masked random pair terminal charge. The common future
is integrated once, with exactly the actual initial ordered increment;
the error pays e/m once per parent. -/
theorem history_short_charge (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J)
    {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m) (t : ℝ≥0) {κ e : ℝ}
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (hs : ShortInput ρ f J ζ t κ e)
    {V : Ω → S} {N : Ω → E} (hV : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (p : S → FM × FM) (hp : Measurable p) (ho : ∀ᵐ w ∂P, (p (V w)).1.toMeasure ≤ (p (V w)).2.toMeasure)
    (A : Set S) (hA : MeasurableSet A)
    (hMass : Integrable (fun w => (gap (p (V w))).toMeasure.real univ) P) :
    (∫ w in V ⁻¹' A, edgeWeight J ζ m (readPair f (p (V w)) (N w) t) ∂P) ≤
      κ/m * (∫ w in V ⁻¹' A, (gap (p (V w))).toMeasure.real univ ∂P) + e/m := by
  let A' := V ⁻¹' A
  have hA' : MeasurableSet A' := hV hA
  let c : S × E → ℝ := fun z => edgeWeight J ζ m (readPair f (p z.1) z.2 t)
  have hc : Measurable c := (edgeWeight_meas hJ ζ m).comp
    ((readPair_meas hf t).comp ((hp.comp measurable_fst).prodMk measurable_snd))
  let q := (Prod.fst ⁻¹' A).indicator c
  have hq : Measurable q := hc.indicator (measurable_fst hA)
  have hb (x : S × E) : ‖q x‖ ≤ 1/m := by
    by_cases h : x ∈ Prod.fst ⁻¹' A
    · rw [show q x = c x from indicator_of_mem h _]
      exact edgeWeight_abs J hζ hm _
    · rw [show q x = 0 from indicator_of_notMem h _]
      simpa using (div_nonneg zero_le_one hm.le)
  have hF := history_integral hV hN hi q hq (1/m) hb
  have eq1 : (fun w => q (V w,N w)) = A'.indicator (fun w => c (V w,N w)) := rfl
  have eq2 : (fun w => ∫ z, q (V w,z) ∂ρ) =
      A'.indicator (fun w => ∫ z, c (V w,z) ∂ρ) := by
    funext w
    by_cases hw : w ∈ A'
    · rw [indicator_of_mem hw]
      apply integral_congr_ae
      exact ae_of_all _ fun z => indicator_of_mem (show (V w,z) ∈ Prod.fst ⁻¹' A from hw) _
    · rw [indicator_of_notMem hw]
      trans ∫ _ : E, (0:ℝ) ∂ρ
      · exact integral_congr_ae (ae_of_all _ fun z =>
          indicator_of_notMem (show (V w,z) ∉ Prod.fst ⁻¹' A from hw) _)
      · simp
  rw [eq1,eq2,integral_indicator hA',integral_indicator hA'] at hF
  change (∫ w in A', c (V w,N w) ∂P) ≤ _
  rw [hF]
  have hInnerMeas : Measurable (fun w => ∫ z, c (V w,z) ∂ρ) :=
    (hc.stronglyMeasurable.integral_prod_right'.measurable).comp hV
  have hBound (w : Ω) : ‖∫ z, c (V w,z) ∂ρ‖ ≤ 1/m := by
    have h := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=fun z : E => c (V w,z))
      (C:=1/m) (ae_of_all ρ fun z => edgeWeight_abs J hζ hm _)
    simpa using h
  have hInner : Integrable (fun w => ∫ z, c (V w,z) ∂ρ) (P.restrict A') :=
    (integrable_const (μ:=P.restrict A') (1/m)).mono' hInnerMeas.aestronglyMeasurable
      (ae_of_all (P.restrict A') hBound)
  have hMA : Integrable (fun w => (gap (p (V w))).toMeasure.real univ) (P.restrict A') :=
    hMass.integrableOn
  have hConst : Integrable (fun _ : Ω => e/m) (P.restrict A') := integrable_const _
  have hR : Integrable (fun w => κ/m * (gap (p (V w))).toMeasure.real univ + e/m) (P.restrict A') :=
    (hMA.const_mul _).add hConst
  have hle : (∫ w in A', ∫ z, c (V w,z) ∂ρ ∂P) ≤
      ∫ w in A', κ/m * (gap (p (V w))).toMeasure.real univ + e/m ∂P := by
    apply integral_mono_ae hInner hR
    filter_upwards [ae_restrict_of_ae ho] with w hw
    exact readerCharge_short hf hJ hζ hm t hκ he hs (p (V w)) hw
  refine hle.trans ?_
  rw [integral_add (hMA.const_mul _) hConst,
    integral_const_mul,integral_const,smul_eq_mul]
  have hpA : (P.restrict A').real univ ≤ 1 := by
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (ENNReal.toReal_mono (by simp) (measure_mono (subset_univ A'))).trans_eq (by simp)
  exact add_le_add_right (mul_le_of_le_one_left (div_nonneg he hm.le) hpA) _

#print axioms history_integral
#print axioms readerF_payoff_integrable
#print axioms edgeWeight_abs
#print axioms readerCharge_integral
#print axioms readerCharge_short
#print axioms history_short_charge
end Unified.Local16.Ancestor14
