import ThroughGuard

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


def actualGain (X Y : Paths.Process Ω) (J : ℕ) (K : ℝ) (i : ℕ) (w : Ω) :=
  min K (Real.log (Local16.massDifference X Y w (meshTime J (i-1)) /
    Local16.massDifference X Y w (meshTime J i)))

theorem Likelihood.expected_actual (h : Likelihood P F X Y d) (J : ℕ) (K : ℝ) :
    let Q := Local16.Bias.law P (Local16.ratio X Y d) 2
    ∀ᵐ w ∂Q, ∀ i, expected P F J K X Y d w i =
      Q[actualGain X Y J K i | F (meshTime J i)] w := by
  intro Q
  apply ae_all_iff.mpr
  intro i
  rw [mesh_time_node]
  change Q[stepLog J K X Y d i | F (node J i)] =ᵐ[Q] _
  apply condExp_congr_ae
  filter_upwards [h.stepLog_eq K J i] with w hw
  rw [hw,actualGain,mesh_time_node,mesh_time_node]
  rfl

def squareCost (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (z^2)

/-- The only stochastic estimates remaining at this point are the actual
prefix estimate, finiteness at the given mesh times and the tilted
conditional gain at physically good scales. No order is needed after 2. -/
theorem ordered_from_inputs {a H ε c k : ℝ} (ha : 0 ≤ a) (hk0 : a = k+1/2)
    (hH : a < H) (he : 0 < ε) (hc : 0 < c) :
    ∃ p G δ r : ℝ, 0 < p ∧ a * Real.log 2 + 1 < G ∧ 0 < δ ∧ 0 < r ∧
      ∀ R : ℝ, 0 ≤ R → ∀ K B : ℝ, 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω}
        {J : ℕ} {d : ℝ}, Likelihood P F X Y d → c * (meshScale J : ℝ) ^ a ≤ d →
        let Q := Local16.Bias.law P (Local16.ratio X Y d) 2
        let V := momentAt X Y J squareCost
        let L := heightAt Y J (a-1/2)
        Q.real (prefixEvent X Y V L J a p R)ᶜ ≤ ε/4 →
        (∀ᵐ w ∂Q, ∀ i ≤ J, Local16.normalized X Y (meshTime J i) squareCost w ≠ ∞) →
        (∀ᵐ w ∂Q, (∀ u ≤ 2, 0 < Local16.massDifference X Y w u) →
          ∀ i : ℕ, 1 ≤ i → i ≤ J →
          Local16.normalized X Y (meshTime J i) squareCost w ≠ ∞ →
          scaleTest X Y d V (heightAt Y J k) J a (priceLevel R δ) B r w i →
          G ≤ Q[actualGain X Y J K i | F (meshTime J i)] w) →
        1-ε ≤ Q.real {w | ∀ u ∈ Set.Icc 0 (1-(meshScale J : ℝ)),
          C⁻¹ * ((meshScale J : ℝ) + u)^H ≤ size X Y w u ∧ size X Y w u ≤ C} := by
  obtain ⟨p,G,δ,r,hp,hG,hδ,hr,hyp⟩ := growth_from_profile.{v} ha hH he hc
  refine ⟨p,G,δ,r,hp,hG,hδ,hr,?_⟩
  intro R hR K B hk
  obtain ⟨C,hC,hd⟩ := hyp R hR K B hk
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F X Y J d h hm Q V L pre fin logr
  rw [mesh_scale_real] at hm ⊢
  refine hd V L h hm (momentAt_nn X Y J squareCost) (heightAt_nn Y J (a-1/2)) pre ?_
  filter_upwards [h.expected_actual J K,logr,h.through_two,fin] with w hw hg hn hf i hi hij ht
  rw [hw i]
  have hh : a - 1/2 = k := by linarith
  unfold L at ht
  rw [hh] at ht
  exact hg hn i hi hij (hf i hij) ht

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.expected_actual
#print axioms SHEUnified.DC30.Likelihood.expected_actual
#check SHEUnified.DC30.ordered_from_inputs
#print axioms SHEUnified.DC30.ordered_from_inputs
