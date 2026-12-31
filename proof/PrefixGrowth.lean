import PriceBridge

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


theorem growth_parameters {a H ε : ℝ} (ha : 0 ≤ a) (hH : a < H) (he : 0 < ε) :
    ∃ p G δ r : ℝ, 0 < p ∧ 2*p = (H-a)*Real.log 2 ∧
      a * Real.log 2 + 1 < G ∧ 0 < δ ∧ (G+2)*δ < min 1 (min (p/2) (1/4)) ∧
      0 < r ∧ r + r / (1 - Real.exp (-p)) ≤ ε/2 := by
  let p := (H-a)*Real.log 2/2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < p := div_pos (mul_pos (sub_pos.mpr hH) hl) (by norm_num)
  let G := a*Real.log 2+2
  have hG : 0 < G+2 := by unfold G; positivity
  let u : ℝ := min 1 (min (p/2) (1/4))
  have hu : 0 < u := by unfold u; positivity
  let v := 1 - Real.exp (-p)
  have hv : 0 < v := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let r := ε/2 / (1+v⁻¹)
  refine ⟨p,G,u/(G+2)/2,r,hp,by unfold p; ring,
    by unfold G; linarith,by positivity,?_,by unfold r; positivity,?_⟩
  · change (G+2) * (u / (G+2) / 2) < u
    rw [← mul_div_assoc,mul_div_cancel₀ _ hG.ne']
    linarith
  · change r+r/v ≤ ε/2
    rw [div_eq_mul_inv,← mul_one r, mul_assoc,one_mul]
    change r*1 + r*v⁻¹ ≤ ε/2
    rw [← mul_add]
    exact le_of_eq (div_mul_cancel₀ _ (by positivity : 1+v⁻¹ ≠ 0))

/-- Direct output on the same mass law. The two remaining probabilistic
inputs are separate. The prefactor and all auxiliary thresholds are
uniform before Ω, noise, mesh, solution pair or initial data are chosen. -/
theorem growth_from_profile {a H ε c : ℝ}
    (ha : 0 ≤ a) (hH : a < H) (he : 0 < ε) (hc : 0 < c) :
    ∃ p G δ r : ℝ, 0 < p ∧ a * Real.log 2 + 1 < G ∧ 0 < δ ∧ 0 < r ∧
      ∀ R : ℝ, 0 ≤ R → ∀ K B : ℝ, 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω}
        {J : ℕ} {d : ℝ} (V L : ℕ → Ω → ℝ), Likelihood P F X Y d →
        c * scale J ^ a ≤ d →
        (∀ i w, 0 ≤ V i w) → (∀ i w, 0 ≤ L i w) →
        let Q := Local16.Bias.law P (Local16.ratio X Y d) 2
        Q.real (prefixEvent X Y V L J a p R)ᶜ ≤ ε/4 →
        (∀ᵐ w ∂Q, ∀ i : ℕ, 1 ≤ i → i ≤ J →
          scaleTest X Y d V L J a (priceLevel R δ) B r w i → G ≤ expected P F J K X Y d w i) →
        1-ε ≤ Q.real {w | ∀ u ∈ Set.Icc 0 (1-scale J),
          C⁻¹ * (scale J + u)^H ≤ size X Y w u ∧ size X Y w u ≤ C} := by
  obtain ⟨p,G,δ,r,hp,eq,hg,hδ,hs,hr,hsmall⟩ := growth_parameters ha hH he
  refine ⟨p,G,δ,r,hp,hg,hδ,hr,?_⟩
  intro R hR K B hk
  obtain ⟨C,hC,hv⟩ := actual_growth_from_budget.{v} (B := B) (R := R) ha hH eq hc hk
    (level_pos hR hδ) hδ hg hs he hr hsmall
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F X Y J d V L h hm hV hL Q hpre hlog
  exact hv (price V L) h hm ((budget_control h hR hδ hV hL hlog).trans hpre)

end SHEUnified.DC30
end
#check SHEUnified.DC30.growth_parameters
#print axioms SHEUnified.DC30.growth_parameters
#check SHEUnified.DC30.growth_from_profile
#print axioms SHEUnified.DC30.growth_from_profile
