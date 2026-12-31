import L13Closed
import L13Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

section General
variable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

lemma integrable_sq (x : Lp K 2 μ) : Integrable (fun a => ‖x a‖ ^ 2) μ := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) x x

theorem sq_limit {u : ℕ → Lp K 2 μ} {x : Lp K 2 μ} {M : A → ℝ}
    (hM : Integrable M μ) (hu : ∀ n, ∀ᵐ a ∂μ, ‖u n a‖ ^ 2 ≤ M a)
    (hx : ∀ᵐ a ∂μ, ‖x a‖ ^ 2 ≤ M a) (hc : ∀ᵐ a ∂μ, Tendsto (fun n => u n a) atTop (𝓝 (x a))) :
    Tendsto u atTop (𝓝 x) := by
  have he : Tendsto (fun n => ∫ a, ‖(u n - x) a‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : A, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (integrable_sq (u n - x)).aestronglyMeasurable) (hM.const_mul 4)
    · intro n
      filter_upwards [hu n,hx,Lp.coeFn_sub (u n) x] with a h₁ h₂ h₃
      rw [Real.norm_of_nonneg (sq_nonneg _),h₃,Pi.sub_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith [sq_nonneg (‖u n a‖ - ‖x a‖)]
    filter_upwards [hc,ae_all_iff.mpr fun n => Lp.coeFn_sub (u n) x] with a h hh
    simp_rw [hh,Pi.sub_apply]
    simpa using (h.sub_const (x a)).norm.pow 2
  simp_rw [← sqnorm,integral_zero] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp he

lemma continuous_of_limit {A : Type*} [TopologicalSpace A] (f : ℝ≥0 → A)
    (h : ∀ t, t ≤ T → ∀ u : ℕ → ℝ≥0, (∀ n, u n ≤ T) → Tendsto u atTop (𝓝 t) →
       Tendsto (fun n => f (u n)) atTop (𝓝 (f t))) : ContinuousOn f (Icc 0 T) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro t
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  exact h _ t.property.2 _ (fun n => (u n).property.2) ((continuous_subtype_val.tendsto t).comp hu)
end General

end AnyRank.Caps
#print axioms AnyRank.Caps.sq_limit
