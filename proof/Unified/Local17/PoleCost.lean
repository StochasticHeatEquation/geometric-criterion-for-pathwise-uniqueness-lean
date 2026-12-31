import Unified.HolderInterior
import Unified.HolderDrivers

/-! Arbitrary positive lag ε. The shifted cut extends to D+ε, and
the kernel is bounded by the lag on the whole interval. We use the
source absorption estimate from Regular.uniform_costs before taking
any supremum over lags. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Poles
open Regular HeatStart Shift Shift.Endpoint Clock Mild

variable {D : ℝ≥0} {a j q : ℝ} {C : ℝ≥0∞}

theorem pole_mass (D : ℝ≥0) {ε : ℝ} (he : 0 < ε) (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ x,
      (∫⁻ p, smoothWeight D a ε x p ∂spaceTime D) ≤ K := by
  refine ⟨_,cut_finite (show (0:ℝ) < (D:ℝ)+ε by positivity) ha ha2,fun x => ?_⟩
  rw [Conv.spaceTime_eq]
  refine le_trans (lintegral_mono_ae ?_) ((setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_sub_left_eq_self (cut ((D:ℝ)+ε) a) ((D:ℝ)+ε,x)))
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have ht : p.1.toNNReal ∈ Ioc 0 D :=
    ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  have hx : (D:ℝ)+ε-p.1 ≤ (D:ℝ)+ε := sub_le_self _ hp.1.le
  simp only [smoothWeight,onTime,indicator_of_mem ht,MildKernel.φ,Real.coe_toNNReal _ hp.1.le,
    div_one,abs_of_nonneg (heatKernel_nonneg _ _),cut,Prod.fst_sub,ite_eq_left hx,kernel,Prod.snd_sub,
    le_refl]

theorem pole_cost {ε : ℝ} (heps : 0 < ε) (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjq : j < q) (hC : C < ∞) (L : ℕ) :
    ∃ Z : ℝ≥0∞, Z < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0} {X : Paths.Process Ω}
      {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → Q ≪ P →
      (∀ᵐ ω ∂Q, ((ξ ω).mass : ℝ) ≤ L) →
      (∫⁻ p, source Q τ u j D p) < ∞ → IsStoppingTime F τ →
      ValueBound Q τ ξ X u D a j q C → ∀ x, (∫⁻ p, smoothWeight D a ε x p * moment Q τ u j p ∂Clock.spaceTime D) ≤ Z := by
  have hk := cut_finite (show (0:ℝ) < (D:ℝ)+2 by positivity) ha.le ha2
  obtain ⟨d,hd,hd',he⟩ := small_slope hC hk
  let U := (2:ℝ≥0∞)^(j-1)
  have hU : U < ∞ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hj) (by simp)
  obtain ⟨B,hB,hb⟩ := small_power (zero_lt_one.trans_le hj) hjq hd hd' hU
  obtain ⟨M,b,hM,hb',hm⟩ := heatSource_bound hD hj hj2 L
  have he' := ENNReal.mul_lt_top hd' hC
  obtain ⟨A,hA,habs⟩ := holder_absorb (NNReal.coe_pos.mpr hD) ha.le ha2
    (ENNReal.add_lt_top.mpr ⟨hB,he'⟩) (ENNReal.mul_lt_top hU hM) he' he
    (b:=fun δ => U*b δ) (fun δ hδ => ENNReal.mul_lt_top hU (hb' δ hδ))
  let E := ENNReal.ofReal (Real.sqrt ε)⁻¹ ^ a
  have hE : E < ∞ := ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans ha).le ENNReal.ofReal_ne_top
  obtain ⟨J,hJ,hj'⟩ := pole_mass D heps ha.le ha2
  refine ⟨E*A + A*J,by finiteness,?_⟩
  intro Ω m P Q _ _ F _ u τ X ξ h hf hQ hL hi hτ hv x
  have hg : Measurable (source Q τ u j D) := source_measurable h.predictable hτ _ _
  obtain ⟨hs,hsM,hsb⟩ := hm Q ξ (h.initial_measurable.mono (F.le 0) le_rfl) hL
  have hU' : Measurable (fun p => U * heatSource Q ξ D j p) := measurable_const.mul hs
  obtain ⟨R,hr,hrA,hrG,_⟩ := habs _ _ hg hU' hi
    (by rw [lintegral_const_mul _ hs]; exact mul_le_mul_right hsM _)
    (fun δ hδ => (hsb δ hδ).mono fun p hh hl hu => mul_le_mul_right (hh hl hu) _)
    (source_inequality h hf hQ ha.le ha2 hj hC hi hτ hv hd' hb)
  have hR : (∫⁻ p, R p ∂spaceTime D) ≤ A := by
    rw [Conv.spaceTime_eq]
    exact (setLIntegral_le_lintegral _ _).trans hrA
  refine le_trans (b := ∫⁻ p, E*R p + A*smoothWeight D a ε x p ∂spaceTime D)
    (lintegral_mono_ae ?_) ?_
  · rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    have ht : p.1.toNNReal ∈ Ioc 0 D :=
      ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
    have w : smoothWeight D a ε x p ≤ E := by
      simp only [smoothWeight,onTime,indicator_of_mem ht,MildKernel.φ,
        Real.coe_toNNReal _ hp.1.le,div_one,abs_of_nonneg (heatKernel_nonneg _ _)]
      exact kernel_le (p:=((D:ℝ)+ε-p.1,x-p.2)) heps (zero_lt_one.trans ha).le
        (show ε ≤ (D:ℝ)+ε-p.1 by linarith [hp.2])
    have g := hrG p
    rw [source,indicator_of_mem hp] at g
    rw [mul_comm]
    refine (mul_le_mul_left g _).trans ?_
    rw [add_mul,add_comm,mul_comm (R p)]
    exact add_le_add_left (mul_le_mul_left w _) _
  rw [lintegral_add_left (show Measurable (fun p => E*R p) from measurable_const.mul hr),
    lintegral_const_mul _ hr,lintegral_const_mul' _ _ hA.ne]
  exact add_le_add (mul_le_mul_right hR _) (mul_le_mul_right (hj' x) _)

end Unified.Local17.Poles

#check Unified.Local17.Poles.pole_mass
#print axioms Unified.Local17.Poles.pole_mass
#check Unified.Local17.Poles.pole_cost
#print axioms Unified.Local17.Poles.pole_cost
