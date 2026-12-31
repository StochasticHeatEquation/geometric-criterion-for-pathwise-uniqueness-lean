import L13CompleteGraph

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Caps
open AnyRank.Refinement
open Unified.Group16Stop
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} {W : Driver P F R}
   {x y : Ω → H}

variable {c d : Fin R.width → Time P}


lemma cauchy_dist {A : Type*} [MetricSpace A] {f : ℕ → A}
    (h : ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (fun n => dist (f (g n)) (f n)) atTop (𝓝 0)) : CauchySeq f := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  by_contra! he
  choose g hg hh using he
  have hl : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  obtain ⟨n,hn⟩ := ((h g hl).eventually (gt_mem_nhds hε)).exists
  exact (hh n).not_gt hn

lemma dominated_cauchy {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → Lp E 2 μ} {M : A → ℝ} (hM : Integrable M μ)
    (hb : ∀ n, ∀ᵐ a ∂μ, ‖f n a‖ ^ 2 ≤ M a)
    (hc : ∀ᵐ a ∂μ, CauchySeq (fun n => f n a)) : CauchySeq f := by
  apply cauchy_dist
  intro g hg
  have he : Tendsto (fun n => f (g n) - f n) atTop (𝓝 0) := by
    refine sq_limit (hM.const_mul 4) ?_ ?_ ?_
    · intro n
      filter_upwards [hb (g n),hb n,Lp.coeFn_sub (f (g n)) (f n)] with a h₁ h₂ h₃
      rw [h₃,Pi.sub_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith [sq_nonneg (‖f (g n) a‖ - ‖f n a‖)]
    · filter_upwards [hb 0,Lp.coeFn_zero E 2 μ] with a h hz
      rw [hz,Pi.zero_apply,norm_zero]
      nlinarith [sq_nonneg ‖f 0 a‖]
    filter_upwards [hc,Lp.coeFn_zero E 2 μ,
      ae_all_iff.mpr fun n => Lp.coeFn_sub (f (g n)) (f n)] with a h hz ha
    simp_rw [hz,Pi.zero_apply,ha,Pi.sub_apply]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [← dist_eq_norm]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h ε hε
    filter_upwards [hg.eventually (eventually_ge_atTop N),eventually_ge_atTop N] with n h₁ h₂
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact hN _ h₁ _ h₂
  simpa only [dist_eq_norm,norm_zero] using he.norm

lemma input_completion {u : ℕ → Time P} {Y : ℝ → Ω → H} {M : ℝ → Ω → ℝ}
    (hm : ∀ᵐ z ∂volume, Integrable (M z) P)
    (hM : Integrable (fun z => ∫ ω, M z ω ∂P))
    (hb : ∀ n, ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, ‖u n z ω‖ ^ 2 ≤ M z ω)
    (he : ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, Tendsto (fun n => u n z ω) atTop (𝓝 (Y z ω))) :
    ∃ a : Time P, Tendsto u atTop (𝓝 a) ∧ ∀ᵐ z ∂volume, ⇑(a z) =ᵐ[P] Y z := by
  have h : CauchySeq u := by
    apply dominated_cauchy hM
    · intro n
      filter_upwards [hm,hb n] with z hi hz
      rw [Innovations.sqnorm]
      exact integral_mono_ae (integrable_sq _) hi hz
    filter_upwards [hm,ae_all_iff.mpr hb,he] with z hi hb' he'
    exact dominated_cauchy hi hb' (he'.mono fun _ h => h.cauchySeq)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨a,ha,nested_limit ha he⟩

end AnyRank.Caps
#print axioms AnyRank.Caps.input_completion
