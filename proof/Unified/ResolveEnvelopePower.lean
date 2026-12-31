import Unified.ResolveEnvelopeLine

/-! Time integrals of source moments on individual vertical lines. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular.Envelope
open HeatStart Shift Shift.Endpoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D : ℝ≥0} {a j q r : ℝ} {C d B : ℝ≥0∞} {L : ℕ}

def startCost (L : ℕ) (r t : ℝ) :=
  ENNReal.ofReal (t ^ ((-1/2:ℝ)*r)) * ENNReal.ofReal L ^ r

lemma startCost_finite (L : ℕ) (hD : 0 < D) (hr : 1 ≤ r) (hr2 : r < 2) :
    (∫⁻ t in Ioc (0:ℝ) (D:ℝ), startCost L r t) < ∞ := by
  have hi : IntegrableOn (fun t => t ^ ((-1/2:ℝ)*r)) (Ioc (0:ℝ) (D:ℝ)) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff
      (NNReal.coe_pos.mpr hD)).mpr (by linarith)
  have hc := ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hr)
    (ENNReal.ofReal_ne_top (r:= (L:ℝ)))
  unfold startCost
  rw [lintegral_mul_const' _ _ hc.ne,← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

lemma startCost_le (hr : 1 ≤ r) (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫⁻ ω, ENNReal.ofReal |evolve (ξ ω) t x| ^ r ∂P) ≤ startCost L r t := by
  refine le_trans (b:=∫⁻ _ω, startCost L r t ∂P) (lintegral_mono_ae ?_) (by simp)
  filter_upwards [hL] with ω hw
  have h0 := zero_le_one.trans hr
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (evolve_mass_le hw ht le_rfl x)) h0).trans_eq ?_
  rw [startCost,Real.rpow_mul ht.le,neg_div,Real.rpow_neg ht.le,Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) h0,ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ h0]

lemma source_line (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (r : ℝ) (D : ℝ≥0) (x : ℝ) :
    line (source P τ u r D) x = ∫⁻ t in Ioc (0:ℝ) (D:ℝ), moment P τ u r (t,x) := by
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioc (0:ℝ) (D:ℝ) <;> simp [source,ht]

lemma line_power_uniform (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hr : 1 ≤ r) (hr2 : r < 2) (hC : C < ∞)
    (L : ℕ)
    (hd : d < ∞) (hB : B < ∞)
    (hb : ∀ x : ℝ≥0∞, (2:ℝ≥0∞)^(r-1) * x^r ≤ B + d*x^q) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] {u : Paths.Field Ω}
      {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → (∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L) →
      ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime F τ →
      (∫⁻ p, source P τ u j D p) < ∞ → ValueBound P τ ξ X u D a j q C →
      ∀ᵐ x ∂volume, line (source P τ u r D) x ≤ A +
        d*C * avg (line (cut ((D:ℝ)+2) a)) (line (source P τ u j D)) x := by
  let U := (2:ℝ≥0∞)^(r-1)
  have hU : U < ∞ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hr) (by simp)
  let I := Ioc (0:ℝ) (D:ℝ)
  let k := cut ((D:ℝ)+2) a
  have hk := measurable_cut ((D:ℝ)+2) a
  have htime : volume I < ∞ := by unfold I; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine ⟨U * (∫⁻ t in I, startCost L r t) + (B+d*C)*volume I,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hU (startCost_finite L hD hr hr2),
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hB,ENNReal.mul_lt_top hd hC⟩) htime⟩,?_⟩
  intro Ω m P inst F hc u X ξ h hf hL τ hτ hi hv
  let G := source P τ u j D
  have hG : Measurable G := source_measurable h.predictable hτ _ _
  filter_upwards [line_ae (centered_source h hf (Measure.AbsolutelyContinuous.refl P)
    ha ha2 hC hi hτ hv)] with x hx
  rw [source_line,← line_conv hk hG x]
  refine le_trans (b:=∫⁻ t in I, U * startCost L r t + ((B+d*C) + d*C * conv k G (t,x)))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hx] with t ht he
    have hw := measurable_evolve (h.initial_measurable.mono (F.le 0) le_rfl) ht.1 x
    have hh := compare_power (v:=fun ω => (u t.toNNReal ω x : ℝ)) (Q:=P) hr hd hb hw
      {ω | (t.toNNReal : WithTop ℝ≥0) ≤ τ ω}
    simp only [abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] at hh
    refine hh.trans (add_le_add (mul_le_mul_right (startCost_le hr hL ht.1 x) _)
      ((add_le_add le_rfl (mul_le_mul_right (he ht) _)).trans_eq ?_))
    change B + d * (C * (1 + conv k G (t,x))) = _
    ring
  have hm : Measurable (fun t => (B+d*C) + d*C * conv k G (t,x)) :=
    measurable_const.add (measurable_const.mul ((measurable_conv hk hG).comp measurable_prodMk_right))
  rw [lintegral_add_right _ hm,lintegral_const_mul' _ _ hU.ne,lintegral_add_left measurable_const,
    setLIntegral_const,lintegral_const_mul' _ _ (ENNReal.mul_lt_top hd hC).ne,← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

lemma line_power (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hr : 1 ≤ r) (hr2 : r < 2) (hC : C < ∞)
    (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    (hd : d < ∞) (hB : B < ∞)
    (hb : ∀ x : ℝ≥0∞, (2:ℝ≥0∞)^(r-1) * x^r ≤ B + d*x^q) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime F τ →
      (∫⁻ p, source P τ u j D p) < ∞ → ValueBound P τ ξ X u D a j q C →
      ∀ᵐ x ∂volume, line (source P τ u r D) x ≤ A +
        d*C * avg (line (cut ((D:ℝ)+2) a)) (line (source P τ u j D)) x := by
  obtain ⟨A,hA,he⟩ := line_power_uniform (j:=j) hD ha ha2 hr hr2 hC L hd hB hb
  exact ⟨A,hA,he h hf hL⟩

end Unified.Regular.Envelope
#print axioms Unified.Regular.Envelope.line_power
