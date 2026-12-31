import Unified.Local16.Atom
import Unified.CoupleEquation
import Unified.ClockCutoff

/-! Recover the mass jump of a regularized weak solution from the original
compact tests, by taking their countable intersection. The constant function
one is not assumed to be an admissible test. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Gaussian Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {b : ℝ → ℝ → ℝ} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}

theorem primitive_cont {f : ℝ → ℝ} {t : ℝ≥0}
    (hi : IntegrableOn f (Ioc (0 : ℝ) t) volume) :
    Tendsto (fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, f s) (𝓝[<] t)
      (𝓝 (∫ s in Ioc (0:ℝ) t, f s)) := by
  have h : IntegrableOn f (Icc (0 : ℝ) t) volume := (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  have hx := intervalIntegral.continuousOn_primitive h (t : ℝ)
    (right_mem_Icc.mpr (NNReal.coe_nonneg t))
  apply hx.tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto t).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr (show r < t from hr).le⟩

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

def massJump (X : Paths.Process Ω) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ((X t ω).mass : ℝ) - ((Function.leftLim (fun r => X r ω) t).mass : ℝ)

variable [F.IsComplete P]

theorem tested_jump (h : JumpEquation D b μ X u) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      pair (X t ω) (Clock.test n) -
        pair (Function.leftLim (fun r => X r ω) t) (Clock.test n) =
      ∫ p in fibre t, markTest b u (Clock.test n) (ω,p) ∂D.N ω := by
  obtain ⟨I,hi,hd⟩ := h.equation _ (Clock.test_smooth n)
  filter_upwards [h.paths.cadlag, hd, compensated_fibre hi] with ω hx hw hj
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le 1
    (Clock.test_smooth n).1.continuous (test_norm n) (hx.tendsto_nhdsLT_leftLim t)
  let v := fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, drift X (Clock.test n) ω s
  have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) := primitive_cont (hw.2 t).2.2.1
  have hl := (tendsto_const_nhds (x := pair (X t ω) (Clock.test n))).sub hp
  have hr := (((tendsto_const_nhds (x := v t)).sub hv).const_mul (1/2 : ℝ)).add (hj t ht)
  rw [sub_self, mul_zero, zero_add] at hr
  refine tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun r => ?_)
  change pair (X t ω) (Clock.test n) - pair (X r ω) (Clock.test n) =
    (1/2 : ℝ) * (v t - v r) + (I t ω - I r ω)
  rw [(hw.2 t).2.2.2, (hw.2 r).2.2.2]
  unfold v
  ring

theorem mass_jumps (h : JumpEquation D b μ X u) :
    ∀ᵐ ω ∂P, (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
      massJump X ω p.1 = p.2.2 * b p.2.1 (u p.1 ω p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        massJump X ω t = 0) := by
  filter_upwards [ae_all_iff.mpr (tested_jump h), time_simple D, time_cases D,
    D.all_atoms_ge_one, D.all_atoms_positive] with ω hw hs hc ha hp
  have hl (t) := (pair_limit (X t ω)).sub (pair_limit (Function.leftLim (fun r => X r ω) t))
  constructor
  · intro p hN ht
    refine tendsto_nhds_unique_of_eventuallyEq (hl p.1) tendsto_const_nhds ?_
    filter_upwards [test_one p.2.1] with n hn
    rw [hw n p.1 ht, time_dirac (ha p hN) (hs _ ht), integral_dirac]
    simp only [markTest, testField, hn, mul_one, max_eq_left (hp p hN).le, mul_comm]
  · intro t ht hnone
    rcases hc t ht with hz | ⟨p,hpt,hN,_⟩
    · refine tendsto_nhds_unique_of_eventuallyEq (hl t) tendsto_const_nhds ?_
      filter_upwards with n
      rw [hw n t ht, hz, integral_zero_measure]
    · exact (hN (hnone p hpt)).elim

end Unified.Local16
