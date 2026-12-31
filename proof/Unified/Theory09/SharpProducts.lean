import Unified.Theory09.CuspProducts

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def sharpHeat (h k x c l : ℝ) :=
  weightedKernel h k x (fun y z => Real.exp (-l*|Real.sqrt (c/h) * (y-z)|))

variable {φ : ℝ → ℝ} {h l : ℝ}

theorem cusp_square_limit (hh : 0 < h) (k x c : ℝ) (hl : 0 ≤ l)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧
    (∀ η : ℝ, 0 < η → ∀ y z, |cuspHeat h k x c l φ η y z| ≤ B) ∧
    ∀ ν, Tendsto (fun η => squarePair (cuspHeat h k x c l φ η) ν)
      (𝓝[>] (0:ℝ)) (𝓝 (squarePair (sharpHeat h k x c l) ν)) := by
  obtain ⟨_,B,_,hB,hw⟩ := weight_window hh le_rfl |x| k
  have hw' (y) : |weight h k x y| ≤ B := by
    rw [abs_of_nonneg (weight_nonneg hh k x _)]
    exact (hw h ⟨le_rfl,le_rfl⟩ x le_rfl _).2
  have hb (η : ℝ) (hη : 0 < η) (y z) : |cuspHeat h k x c l φ η y z| ≤ B*B := by
    obtain ⟨hd,hk',hp,h₁⟩ := dilate_data hc hk hn hi hη
    rw [cuspHeat,weightedKernel,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (cusp_unit l hd hk' hl hp h₁ _)).trans
        (mul_le_mul (hw' y) (hw' z) (abs_nonneg _) hB.le)
  refine ⟨B*B,by positivity,hb,fun ν => ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*B)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨hd,hk',_,_⟩ := dilate_data hc hk hn hi (show 0 < η from hη)
    have hu : Continuous (smoothCusp l (dilate φ η)) :=
      continuous_iff_continuousAt.mpr fun y => (cusp_deriv l hd hk' y).continuousAt
    have hw'' := weight_measurable hh k x
    exact (((hw''.comp measurable_fst).mul (hw''.comp measurable_snd)).mul
      (hu.measurable.comp (measurable_const.mul
        (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact .of_forall fun p => (Real.norm_eq_abs _).le.trans (hb η hη _ _)
  · exact .of_forall fun p => (smooth_limit hc hk hn hi hl
      (Real.sqrt (c/h) * (p.1-p.2))).const_mul _

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Outer one-sided limit. The last conclusion concerns the sum of heat
terms and does not split its singular and absolutely continuous parts. -/
theorem sharp_products (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h) (k x c : ℝ) (hl : 0 ≤ l)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    let σ := shapeStop X u a (2*γ) n T t
    let A := ∫ p, (weight h k x p.2)^2 * rate u (2*γ) p ∂(stopped P σ).prod volume
    let K := cuspHeat h k x c l φ
    let G := sharpHeat h k x c l
    let E := fun L => ∫ ω, finalPair X σ t L ω ∂P
    Integrable (finalPair X σ t G) P ∧
    Tendsto (fun η => squarePair (K η) μ) (𝓝[>] (0:ℝ)) (𝓝 (squarePair G μ)) ∧
    Tendsto (fun η => E (K η)) (𝓝[>] (0:ℝ)) (𝓝 (E G)) ∧
    Tendsto (fun η => heatMean P X σ (K η)) (𝓝[>] (0:ℝ))
      (𝓝 (E G - squarePair G μ - 2*A)) := by
  intro σ A K G E
  obtain ⟨hq,hf⟩ := cusp_products S ha n T t hh k x c hl hc hk hn hi
  obtain ⟨B,hB,hb,ht⟩ := cusp_square_limit (ha.trans_le hh) k x c hl hc hk hn hi
  let M := (μ.mass:ℝ) + n
  have hm := stopped_terminal_mass S.paths a (2*γ) n T t
  have hd (η : ℝ) (hη : 0 < η) (ω : Ω)
      (hω : ((X (endTime σ t ω) ω).mass:ℝ) ≤ M) :
      ‖finalPair X σ t (K η) ω‖ ≤ B*M^2 :=
    (square_bound (hb η hη) _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hω 2) hB)
  have hp (ω : Ω) : Tendsto (fun η => finalPair X σ t (K η) ω) (𝓝[>] (0:ℝ))
      (𝓝 (finalPair X σ t G ω)) := ht _
  have hE : Tendsto (fun η => E (K η)) (𝓝[>] (0:ℝ)) (𝓝 (E G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*M^2)
      ?_ ?_ (integrable_const _) (.of_forall hp)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hf η hη).1.1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact hm.mono (hd η hη)
  refine ⟨?_,ht μ,hE,?_⟩
  · let V := fun η : ℝ => if 0 < η then finalPair X σ t (K η) else (0 : Ω → ℝ)
    have hv (η) : AEStronglyMeasurable (V η) P := by
      unfold V
      split
      · exact (hf η (by assumption)).1.1.aestronglyMeasurable
      · exact aestronglyMeasurable_const
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hv ?_) (B*M^2) ?_
    · filter_upwards with ω
      refine (hp ω).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [V,ite_eq_left (show 0 < η from hη)]
    · filter_upwards [hm] with ω hω
      apply le_of_tendsto (hp ω).norm
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact hd η hη ω hω
  · refine ((hE.sub (ht μ)).sub hq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact sub_eq_iff_eq_add.mpr (hf η hη).1.2.2.2

end Unified.Theory09
