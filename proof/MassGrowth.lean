import GainIntervals

/-! The remaining ordered-growth input is an upper bound, a budget for
exceptional scales and the lower bound on the canonical Q-conditional
clipped log gain on good scales. M, Q, and all conditional means are fixed
by the ordered solutions. No crossing, positivity or variance input. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}

theorem Likelihood.grid_positive (h : Likelihood P F X Y d) (J : ℕ) :
    ∀ᵐ ω ∂massLaw P X Y d, size X Y ω 0 = d ∧ ∀ i, 0 < size X Y ω (start J i) := by
  have hac : massLaw P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [(h.initial.and h.nn).filter_mono hac.ae_le,
    ae_all_iff.mpr (fun i => h.nonzero (node_le J i))] with ω hw hn
  constructor
  · have hv := hw.1
    simp only [ratioTwo,min_eq_left (by norm_num : (0:ℝ≥0) ≤ 2),Local16.ratio] at hv
    simpa only [size,Real.toNNReal_zero,one_mul] using (div_eq_iff h.pos.ne').mp hv
  · intro i
    have hv := lt_of_le_of_ne (hw.2 _) (hn i).symm
    rw [ratioTwo,min_eq_left (node_le J i),Local16.ratio,lt_div_iff₀ h.pos,zero_mul] at hv
    exact hv

structure Budget (J : ℕ) (a p G B D δ r R : ℝ) (M : ℝ → ℝ) (W μ : ℕ → ℝ) : Prop where
  upper : ∀ u ∈ Set.Icc 0 (1 - scale J), M u ≤ R
  nn : ∀ i, 1 ≤ i → i ≤ J → 0 ≤ W i
  budget : ∀ n, 1 ≤ n → n ≤ J → ∑ i ∈ Ioc 0 n, W i ≤
    D * (δ * ((n:ℝ)+1+deficit J p (ell J a M)))
  good : ∀ i, 1 ≤ i → i ≤ J → W i < D → ell J a M i < B →
    r * M 0 ≤ M (start J i) → G ≤ μ i

theorem Likelihood.prefix_bound (h : Likelihood P F X Y d) {a p c G B D δ r R : ℝ}
    (hk : 1 ≤ K) (hm : c * scale J ^ a ≤ d) (W : Ω → ℕ → ℝ) :
    (massLaw P X Y d).real {ω | Prefix J a p c G B D δ r R (size X Y ω)
      (W ω) (expected P F J K X Y d ω)}ᶜ ≤
    (massLaw P X Y d).real {ω | Budget J a p G B D δ r R (size X Y ω)
      (W ω) (expected P F J K X Y d ω)}ᶜ := by
  have := h.prob
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.grid_positive J,h.expected_nn hk J] with ω hp he
  intro hn hb
  change Budget J a p G B D δ r R (size X Y ω) (W ω) (expected P F J K X Y d ω) at hb
  exact hn ⟨hm.trans_eq hp.1.symm,fun i _ => hp.2 i,hb.upper,hb.nn,hb.budget,
    fun i _ _ => he i,hb.good⟩

theorem actual_growth_from_budget {a p c K G B D δ r R H ε : ℝ}
    (ha : 0 ≤ a) (hH : a < H) (hp : 2*p = (H-a)*Real.log 2)
    (hc : 0 < c) (hk : 1 ≤ K) (hd : 0 < D) (hδ : 0 < δ)
    (hg : a * Real.log 2 + 1 < G) (hs : (G+2)*δ < min 1 (min (p/2) (1/4)))
    (he : 0 < ε) (hr : 0 < r) (hsmall : r + r / (1 - Real.exp (-p)) ≤ ε/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω}
      {J : ℕ} {d : ℝ} (W : Ω → ℕ → ℝ), Likelihood P F X Y d →
      c * scale J ^ a ≤ d →
      (massLaw P X Y d).real {ω | Budget J a p G B D δ r R (size X Y ω)
        (W ω) (expected P F J K X Y d ω)}ᶜ ≤ ε/4 →
      1-ε ≤ (massLaw P X Y d).real {ω | ∀ u ∈ Set.Icc 0 (1-scale J),
        C⁻¹ * (scale J + u)^H ≤ size X Y ω u ∧ size X Y ω u ≤ C} := by
  obtain ⟨C,hC,hv⟩ := ordered_growth_from_prefix.{v} (K := K) (B := B) (R := R)
    ha hH hp hc hd hδ hg hs (V := K^2+4) (by positivity) he hr hsmall
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F X Y J d W h hm hb
  have := h.prob
  have hz := h.dips J p hr
  exact hv ((h.prefix_bound hk hm W).trans hb) (h.intervals hk J) hz.1 hz.2

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.grid_positive
#print axioms SHEUnified.DC30.Likelihood.grid_positive
#check SHEUnified.DC30.actual_growth_from_budget
#print axioms SHEUnified.DC30.actual_growth_from_budget
