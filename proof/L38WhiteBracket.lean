import L38WhiteEnergy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory13.DC30

namespace WhiteSite
open Theory05.Walsh
open Unified.Theory12 (sites SiteEquation zeroOutside siteSource site_pred site_local
  continuous_pred sigma0 seed tile tile_iff site_nonneg)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {n : ℕ} {ξ γ v : ℝ} {μ : Measure ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ}

/-- The same W and the original versions J appear on both sides. -/
theorem weighted_spec (hg : 0 ≤ γ) (hx : SiteEquation W μ v ξ γ X J) (w : State) :
    ∃ (p : PredictableField F (fieldW ξ γ X w))
      (l : LocallySquareIntegrable P (fieldW ξ γ X w)),
      ∀ᵐ ω ∂P, ∀ t, localIntegral W p l t ω = weightedJ w J t ω := by
  have hp (j) := continuous_pred (hx.adapted j) (fun ω => hx.cont ω j)
  have ps : ∀ j, PredictableField F (sources ξ γ X j) := fun j =>
    site_pred hp (ix n j)
  have ls : ∀ j, LocallySquareIntegrable P (sources ξ γ X j) := fun j =>
    site_local hg hp hx.cont (ix n j)
  unfold fieldW
  refine ⟨pred_mix ps (coeff n w),local_mix ps ls (coeff n w),?_⟩
  have h := integral_mixture (W := W) ps ls (coeff n w)
    (fun t ω j => J t ω (ix n j)) (fun j => hx.integral (ix n j))
  filter_upwards [h] with ω hw t
  rw [hw,weightedJ,← enum_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff,zeroOutside,dite_eq_left (ix n j).property,mul_assoc]

def clockW (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (w : State) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in Ioc (0:ℝ) t, variance (sites n) (1/n) ξ γ w (cells X s ω)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem replace_local {A B : ℝ≥0 → Ω → ℝ}
    (h : Locally (fun Z => Martingale Z F P) F A P)
    (e : ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω) :
    Locally (fun Z => Martingale Z F P) F B P := by
  obtain ⟨ρ,hρ,hm⟩ := h
  refine ⟨ρ,hρ,fun n => replace_mg (hm n) ?_⟩
  intro t
  filter_upwards [e] with ω hw
  by_cases hb : ω ∈ {ω | ⊥ < ρ n ω}
  · simp only [stoppedProcess,Set.indicator_of_mem hb,hw]
  · simp only [stoppedProcess,Set.indicator_of_notMem hb]

/-- The weighted physical integral is a continuous local martingale, and its
square minus this predictable increasing clock is a local martingale. -/
theorem weighted_bracket (hn : 0 < n) (hg : 0 ≤ γ)
    (hx : SiteEquation W μ v ξ γ X J) (w : State) :
    (∀ ω, Continuous (fun t => weightedJ w J t ω)) ∧
    Locally (fun Z => Martingale Z F P) F (weightedJ w J) P ∧
    clockW ξ γ X w 0 = 0 ∧ IsStronglyPredictable F (clockW ξ γ X w) ∧
    (∀ᵐ ω ∂P, Monotone (fun t => clockW ξ γ X w t ω) ∧
      Continuous (fun t => clockW ξ γ X w t ω)) ∧
    Locally (fun Z => Martingale Z F P) F
      (fun t ω => weightedJ w J t ω ^ 2 - clockW ξ γ X w t ω) P := by
  obtain ⟨p,l,he⟩ := weighted_spec hg hx w
  have hq : clockW ξ γ X w = realEnergy (fieldW ξ γ X w) := by
    funext t ω
    exact (energy_eq hn ξ hg w hx.cont ω t).symm
  rw [hq]
  obtain ⟨hz,hp,hr,hs⟩ := localIntegral_bracket W p l
  refine ⟨?_,replace_local (localIntegral_spec W p l).2.2.2.1 he,hz,hp,
    hr.mono (fun _ h => ⟨h.1,h.2.1⟩),replace_local hs ?_⟩
  · intro ω
    have co (i : ℤ) (hi : i ∈ sites n) :
        Continuous (fun t => w i * zeroOutside (sites n) (J t ω) i) := by
      simp only [zeroOutside,dite_eq_left hi]
      exact continuous_const.mul ((hx.integral ⟨i,hi⟩).1 ω)
    exact (continuous_finsetSum (sites n) co).const_mul (1/(n:ℝ))
  · filter_upwards [he] with ω h t
    rw [compensatedSquare,h]

/-- The exponential is a true martingale at each stop, for every t ≥ 0.
No integrability assumption on the unstopped exponential is used. -/
theorem weighted_exp (hn : 0 < n) (hg : 0 ≤ γ) (hx : SiteEquation W μ v ξ γ X J)
    (w : State) (T : ℝ≥0) (g : ℝ) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ k, IsStoppingTime F (fun ω => (τ k ω : WithTop ℝ≥0))) ∧
      (∀ᵐ ω ∂P, ∀ᶠ k in atTop, T ≤ τ k ω) ∧
      ∀ k, Martingale (fun t ω => Real.exp (-g - weightedJ w J (min t (τ k ω)) ω -
        clockW ξ γ X w (min t (τ k ω)) ω / 2)) F P := by
  obtain ⟨p,l,he⟩ := weighted_spec hg hx w
  obtain ⟨τ,hτ,hc,hm⟩ := localized_exponential W p l T g
  refine ⟨τ,hτ,hc,fun k => replace_mg (hm k) ?_⟩
  intro t
  filter_upwards [he] with ω h
  rw [h,clockW,energy_eq hn ξ hg w hx.cont]

end WhiteSite
end Unified.Theory13.DC30
