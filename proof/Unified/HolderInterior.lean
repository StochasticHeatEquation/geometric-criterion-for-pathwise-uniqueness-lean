import Unified.HolderCenter
import Unified.HolderConv
import Unified.HolderCosts

/-! Uniform strip and endpoint costs for conditional moments. The only
integrability needed at first is finiteness for each individual stop. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [F.IsComplete P]

theorem source_inequality (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hQ : Q ≪ P) (ha : 1 ≤ a) (ha2 : a ≤ 2) (hj : 1 ≤ j) (hC : C < ∞)
    (hi : (∫⁻ p, source Q τ u j D p) < ∞) (hτ : IsStoppingTime F τ)
    (hv : ValueBound Q τ ξ X u D a j q C) {B d : ℝ≥0∞} (hd : d < ∞)
    (hb : ∀ x : ℝ≥0∞, (2:ℝ≥0∞)^(j-1) * x^j ≤ B + d*x^q) :
    ∀ᵐ p ∂volume, source Q τ u j D p ≤ B + d*C +
      (2:ℝ≥0∞)^(j-1) * heatSource Q ξ D j p +
      d*C * conv (cut ((D:ℝ)+2) a) (source Q τ u j D) p := by
  filter_upwards [centered_source h hf hQ ha ha2 hC hi hτ hv] with p hp
  by_cases ht : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ)
  · rw [source,indicator_of_mem ht,heatSource,indicator_of_mem ht]
    have hw := measurable_evolve (h.initial_measurable.mono (F.le 0) le_rfl) ht.1 p.2
    have hpow := compare_power (v:=fun ω => (u p.1.toNNReal ω p.2 : ℝ))
      (Q:=Q) hj hd hb hw {ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω}
    have hpow' := hpow.trans (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_right (hp ht) _)))
    simp only [abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] at hpow'
    refine hpow'.trans_eq ?_
    unfold source
    ring
  exact (show source Q τ u j D p = 0 from indicator_of_notMem ht _).le.trans zero_le


def TestCosts (Q : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (D : ℝ≥0) (a j H : ℝ) (Z : ℝ≥0∞) : Prop :=
  (∀ ε ∈ Ioc (0:ℝ) 1, ∀ x,
    (∫⁻ p, smoothWeight D a ε x p * moment Q τ u j p ∂Clock.spaceTime D) ≤ Z) ∧
  (∀ x z ε : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
    (∫⁻ p, deltaWeight D a H x z ε p * moment Q τ u j p ∂Clock.spaceTime D) ≤ Z)

theorem uniform_costs (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjq : j < q) (hH : 0 < H)
    (hH' : H < min 1 ((3-a)/a)) (hC : C < ∞) (L : ℕ) :
    ∃ Z : ℝ≥0∞, Z < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0} {X : Paths.Process Ω}
      {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → Q ≪ P →
      (∀ᵐ ω ∂Q, ((ξ ω).mass : ℝ) ≤ L) →
      (∫⁻ p, source Q τ u j D p) < ∞ → IsStoppingTime F τ →
      ValueBound Q τ ξ X u D a j q C → TestCosts Q τ u D a j H Z := by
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
  obtain ⟨Z,hZ,hz⟩ := holder_costs hD ha ha2 hH hH' hA
  refine ⟨Z,hZ,?_⟩
  intro Ω m P Q _ _ F _ u τ X ξ h hf hQ hL hi hτ hv
  have hg : Measurable (source Q τ u j D) := source_measurable h.predictable hτ _ _
  obtain ⟨hs,hsM,hsb⟩ := hm Q ξ (h.initial_measurable.mono (F.le 0) le_rfl) hL
  have hU' : Measurable (fun p => U * heatSource Q ξ D j p) := measurable_const.mul hs
  obtain ⟨R,hr,hrA,hrG,hrS⟩ := habs _ _ hg hU' hi
    (by rw [lintegral_const_mul _ hs]; exact mul_le_mul_right hsM _)
    (fun δ hδ => (hsb δ hδ).mono fun p hh hl hu => mul_le_mul_right (hh hl hu) _)
    (source_inequality h hf hQ ha.le ha2 hj hC hi hτ hv hd' hb)
  obtain ⟨hs',hd'⟩ := hz _ _ hg hr hrA hrG hrS
  have heq (w : ℝ × ℝ → ℝ≥0∞) :
      (∫⁻ p, w p * moment Q τ u j p ∂Clock.spaceTime D) =
      (∫⁻ p, w p * source Q τ u j D p ∂Clock.spaceTime D) := by
    rw [Conv.spaceTime_eq]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    rw [source,indicator_of_mem hp]
  exact ⟨fun ε he x => (heq _).trans_le (hs' ε he x),
    fun x z ε hx he => (heq _).trans_le (hd' x z ε hx he)⟩

end Unified.Regular
