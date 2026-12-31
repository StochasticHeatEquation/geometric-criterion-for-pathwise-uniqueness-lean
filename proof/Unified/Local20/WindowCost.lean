import Unified.Local20.WindowEnergy

/-! Uniform nonlinear bound for the stopped stochastic clock in terms of
the first and second spacetime norms. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

def budget (ρ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  1 + massInt u T ω + sectionNorm ρ u T ω

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_clock (a : Stable.Index) (hγ : 1/a.val ≤ γ) (hγ' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (hr : IsStoppingTime F ρ)
    (T : ℝ≥0) {C : ℝ} (hC : ∀ s y, ‖Conv.atom T s y‖ ≤ C) (ω : Ω)
    (hf : budget ρ u T ω ≠ ∞) :
    Tail.clock a.val 0 T (keep T γ ρ u) ω ^ (1/a.val) ≤
      (‖C‖ₑ ^ a.val * 2) ^ (1/a.val) * budget ρ u T ω ^ γ := by
  let R := budget ρ u T ω
  let f := slice (stopField ρ (realField u)) ω
  have ha := zero_lt_one.trans a.property.1
  have hg := (one_div_pos.mpr ha).trans_le hγ
  have hj := (div_le_iff₀' ha).mp hγ
  have hj' := (mul_lt_of_lt_one_right ha hγ').trans a.property.2
  have hm : Measurable f := slice_meas (show Tail.Pred F (stopField ρ (realField u))
    from (val_pred hu).stopField hr) ω
  have hR : R ≠ 0 := by unfold R budget; positivity
  have h1 : (∫⁻ p, ‖f p‖ₑ ∂Clock.spaceTime T) ≤ R := by
    refine le_trans ?_ (show massInt u T ω ≤ R from le_add_self.trans le_self_add)
    refine lintegral_mono fun p => ?_
    simp only [f,slice,stopField,realField,val]
    split <;> simp
  have h2 : eLpNorm' f 2 (Clock.spaceTime T) ≤ R := by
    have hb : eLpNorm f 2 (Clock.spaceTime T) ≤ R := le_add_self
    rwa [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hb
  have hi := power_bound hj hj' hR hf hm (Clock.spaceTime T) h1 h2
  have hx : Tail.clock a.val 0 T (keep T γ ρ u) ω ≤
      ‖C‖ₑ ^ a.val * (2 * R ^ (a.val*γ)) := by
    refine le_trans ?_ (mul_le_mul_right hi _)
    rw [Tail.prod_clock (keep_pred hr hu T γ),NNReal.coe_zero,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ha.le eNorm_ne_top).ne]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := (T:ℝ))))] with p hp
    simp only [keep,f,slice,realField,stopField,Real.toNNReal_pos.mpr hp.1,true_and]
    split
    · simp only [Conv.integrand,← ofReal_norm,norm_smul,Real.norm_of_nonneg
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _),Real.norm_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ENNReal.mul_rpow_of_nonneg _ _ ha.le,
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg.le,← ENNReal.rpow_mul]
      rw [mul_comm γ a.val,mul_comm]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        ((hC _ _).trans (le_abs_self C))) ha.le) _
    · simp [ENNReal.zero_rpow_of_pos ha]
  refine (ENNReal.rpow_le_rpow hx (by positivity)).trans_eq ?_
  rw [← mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
    show a.val*γ*(1/a.val) = γ by field_simp]

end Unified.Local20.Window
#print axioms Unified.Local20.Window.cut_clock
