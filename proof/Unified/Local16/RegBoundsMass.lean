import Unified.Local16.RegBoundsBase
import Unified.ClockCutoff

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
open Unified
namespace RegularizedBounds
open Unified.Clock Unified.Gaussian Unified.Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}

/- The three compact cutoff facts are the elementary proofs from
   Unified.Local16.Mass, isolated from the atom module. -/
namespace Cutoffs
theorem test_norm (n : ℕ) (y : ℝ) : ‖Clock.test n y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Clock.test_nonneg _ _)]
  exact Clock.bump.le_one

theorem test_one (y : ℝ) : ∀ᶠ n : ℕ in atTop, Clock.test n y = 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |y|)]
    with n hn using Clock.test_core hn

theorem pair_limit (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => pair ν (Clock.test n)) atTop (𝓝 (ν.mass : ℝ)) := by
  have h : (∫ _ : ℝ, (1 : ℝ) ∂(ν : Measure ℝ)) = (ν.mass : ℝ) := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal]
  rw [← h]
  exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (Clock.test_smooth n).1.continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (test_norm n)) (ae_of_all _ fun y =>
      tendsto_const_nhds.congr' ((test_one y).mono fun _ h' => h'.symm))

end Cutoffs

/- Adapted from Group 05's Mass05 to the original RootInput of Group 26.
   The density u and the noise coefficient b may differ. -/
theorem cutoff_lim (x : ℝ) : Tendsto (fun n => Clock.test n x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((Cutoffs.test_one x).mono fun _ he => he.symm)

omit m in
theorem drift_lim {ω : Ω} (hc : IsCadlag (fun t => X t ω)) (T : ℝ≥0) :
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, drift X (Clock.test n) ω s) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := below_some_level hc T
  obtain ⟨C,hC,hb⟩ := test_second_bound
  have lim : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)^2 * L * (T:ℝ)) atTop (𝓝 0) := by
    have e := ((tendsto_const_nhds (x := C)).mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)).mul_const (L:ℝ)
    simpa only [one_mul,one_div,inv_pow,div_eq_mul_inv,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,zero_mul] using e.mul_const (T:ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ lim
  intro n
  refine (norm_setIntegral_le_of_norm_le_const (C := C / ((n:ℝ)+1)^2 * L) measure_Ioc_lt_top ?_).trans_eq ?_
  · intro s hs
    exact (pairing_bound (hb n) (X s.toNNReal ω)).trans
      (mul_le_mul_of_nonneg_left (hL s.toNNReal ⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩).le
        (by positivity))
  · simp [measureReal_def,Real.volume_Ioc]

theorem identify (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    {I : ℝ≥0 → Ω → ℝ} {K : ℕ → ℝ≥0 → Ω → ℝ}
    (hi : ∀ ω, IsCadlag (fun t => I t ω))
    (conv : ∀ T, TendstoInMeasure P (fun n => K n T) atTop (I T))
    (eq : ∀ n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      pair (X T ω) (Clock.test n) = pair μ (Clock.test n) +
        1/2 * (∫ s in Ioc (0:ℝ) T, drift X (Clock.test n) ω s) + K n T ω) :
    ∀ᵐ ω ∂P, ∀ T, ((X T ω).mass : ℝ) = (μ.mass : ℝ) + I T ω := by
  apply Stable.cadlag_indistinguishable
    (I := fun t ω => ((X t ω).mass : ℝ)) (J := fun t ω => (μ.mass : ℝ) + I t ω)
  · exact hc.mono fun _ hx =>
      hx.continuous_comp (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
  · exact ae_of_all _ fun ω => (hi ω).continuous_comp (continuous_const.add continuous_id)
  intro T
  obtain ⟨k,hk,hconv⟩ := (conv T).exists_seq_tendsto_ae
  filter_upwards [hc,hconv,ae_all_iff.mpr eq] with ω hw hv he
  have ht := (((Cutoffs.pair_limit μ).add ((drift_lim hw T).const_mul (1/2:ℝ))).comp
    hk.tendsto_atTop).add hv
  have e := tendsto_nhds_unique ((Cutoffs.pair_limit (X T ω)).comp hk.tendsto_atTop)
    (ht.congr' (Eventually.of_forall fun n => (he (k n) T).symm))
  simpa only [mul_zero,add_zero] using e

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u b : Paths.Field Ω} {W : WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_identity (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput W 1 μ X b) :
    ∃ (hp : PredictableField F (integrand 1 b 1))
      (hl : LocallySquareIntegrable P (integrand 1 b 1)),
      (∀ ω, Continuous (fun t => Real.sqrt 2 * localIntegral W hp hl t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, ((X t ω).mass : ℝ) =
        (μ.mass : ℝ) + Real.sqrt 2 * localIntegral W hp hl t ω := by
  let a := h
  let f : ℕ → Test := fun n p => Clock.test n p.2
  have hm (n) : Measurable (f n) := (test_smooth n).1.continuous.measurable.comp measurable_snd
  have hb (n) (z : ℝ≥0 × ℝ) : ‖f n z‖ ≤ 1 := Cutoffs.test_norm n z.2
  have he : ∀ᵐ ω ∂P, ∀ T, ((X T ω).mass : ℝ) =
      (μ.mass : ℝ) + a.noise T 1 ω := by
    refine identify (μ := μ) (K := fun n t => a.noise t (f n)) (I := fun t => a.noise t 1)
      data.cadlag (fun ω => (a.noise_continuous Gaussian.Solution.goodOne ω).isCadlag)
      (fun T => a.noise_limit hm hb Gaussian.Solution.goodOne (fun z => cutoff_lim z.2) T) ?_
    intro n
    obtain ⟨_,hl,hw⟩ := h.equation _ (test_smooth n)
    have hg : Good (f n) := ⟨hm n,1,hb n⟩
    filter_upwards [hw] with ω hx t
    simp only [Gaussian.RootInput.noise,dite_eq_left hg]
    exact (hx t).2.2.2
  refine ⟨predictable_integrand a.predictable 1 Gaussian.Solution.goodOne.1,
    a.testLocal Gaussian.Solution.goodOne,fun ω => ?_,?_⟩
  · exact continuous_const.mul ((localIntegral_spec W _ (a.testLocal Gaussian.Solution.goodOne)).1.1 ω)
  · simpa only [Gaussian.RootInput.noise,dite_eq_left Gaussian.Solution.goodOne] using he

open Unified.Stable
theorem jump_identity (data : Paths.WeakData P F α.val μ X u)
    (h : Stable.RootInput D 1 μ X b) :
    ∃ I, Compensated D (timeMarkField 1 b 1) I ∧
      Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, ((X t ω).mass : ℝ) = (μ.mass : ℝ) + I t ω := by
  let a := h
  let v := b
  have hp := timeMarkField_predictable a.predictable 1 Gaussian.Solution.goodOne.1
  have hc : LocalCost α P (timeMarkField 1 v 1) :=
    timeMarkField_localCost a.predictable zero_le_one (B := 1) (fun _ => by simp) a.global_clock
  obtain ⟨I,hi,ha,_,hr⟩ := (D.exists_compensated_iff hp).mpr hc
  have hex (n : ℕ) : ∃ K, Compensated D (fun z => markField 1 v (Clock.test n) z.1 z.2) K ∧
      ∀ᵐ ω ∂P, ∀ t, pair (X t ω) (Clock.test n) = pair μ (Clock.test n) +
        1/2 * (∫ s in Ioc (0:ℝ) t, drift X (Clock.test n) ω s) + K t ω := by
    obtain ⟨_,K,hk,he⟩ := h.equation _ (test_smooth n)
    exact ⟨K,hk,he.mono fun _ hw t => (hw t).2.2.2⟩
  choose K hk he using hex
  refine ⟨I,hi,ha,hr,identify (I := I) (K := K) (μ := μ) data.cadlag hr ?_ he⟩
  intro T
  refine Compensated.dominated (v := fun n z => markField 1 v (Clock.test n) z.1 z.2)
    (K := K) hk hi hc ?_ ?_ T
  · intro n z
    simp only [markField,timeMarkField,abs_mul,Pi.one_apply,one_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using (Cutoffs.test_norm n z.2.2.1))) (abs_nonneg _)
  · intro z
    exact ((cutoff_lim z.2.2.1).mul
      (tendsto_const_nhds (x := (v z.2.1 z.1 z.2.2.1 : ℝ) ^ (1:ℝ)))).mul
        (tendsto_const_nhds (x := max z.2.2.2 0))

end RegularizedBounds
