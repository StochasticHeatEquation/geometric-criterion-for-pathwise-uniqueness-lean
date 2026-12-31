import OrderedCase

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


variable {α γ k c C : ℝ} [F.IsComplete P] [F.IsRightContinuous]

def tilted (z : OrderedCase P F α γ k c C J) :=
  Local16.Bias.law P (Local16.ratio z.X z.Y z.d) 2

def prefixInputs (p R ε : ℝ) (z : OrderedCase P F α γ k c C J) : Prop :=
  let V := momentAt z.X z.Y J squareCost
  let L := heightAt z.Y J k
  (tilted z).real (prefixEvent z.X z.Y V L J (k+1/2) p R)ᶜ ≤ ε ∧
  (∀ᵐ w ∂tilted z, ∀ i ≤ J, Local16.normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞)

def gainInputs (G r D K B : ℝ) (z : OrderedCase P F α γ k c C J) : Prop :=
  let V := momentAt z.X z.Y J squareCost
  let L := heightAt z.Y J k
  let Q := tilted z
  ∀ᵐ w ∂Q, (∀ u ≤ 2, 0 < Local16.massDifference z.X z.Y w u) →
    ∀ i : ℕ, 1 ≤ i → i ≤ J →
    Local16.normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞ →
    scaleTest z.X z.Y z.d V L J (k+1/2) D B r w i →
    G ≤ Q[actualGain z.X z.Y J K i | F (meshTime J i)] w

def growthOutput (H ε R : ℝ) (z : OrderedCase P F α γ k c C J) : Prop :=
  IsProbabilityMeasure (tilted z) ∧
    1-ε ≤ (tilted z).real {w | ∀ u ∈ Set.Icc 0 (1-(meshScale J : ℝ)),
      R⁻¹ * ((meshScale J : ℝ)+u)^H ≤ size z.X z.Y w u ∧ size z.X z.Y w u ≤ R}

def atSmall (α γ k c C : ℝ)
    (T : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, OrderedCase P F α γ k c C J → Prop) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      (z : OrderedCase P F α γ k c C J), z.ξ ≤ η → Set.Icc (-R) R ⊆ z.A → T z

/-- Conditional downstream theorem. Both bounds are quantified uniformly
on the original starts and the same driver. For each fixed h the two
regularization windows are intersected before instantiating any start. -/
theorem ordered_uniform {H ε : ℝ} (hγ : 1/α ≤ γ) (hγ' : γ < 1)
    (hc : 0 < c) (ha : 0 ≤ k+1/2) (hH : k+1/2 < H) (he : 0 < ε)
    (hpre : ∀ p e : ℝ, 0 < p → 0 < e →
      ∃ R : ℝ, 0 ≤ R ∧ atSmall.{v} α γ k c C (fun z => prefixInputs p R e z))
    (hlog : ∀ G r D : ℝ, 0 < G → 0 < r → 0 < D →
      ∃ K B : ℝ, 1 ≤ K ∧ atSmall.{v} α γ k c C (fun z => gainInputs G r D K B z)) :
    ∃ U : ℝ, 0 < U ∧ atSmall.{v} α γ k c C (fun z => growthOutput H ε U z) := by
  obtain ⟨p,G,δ,r,hp,hG,hδ,hr,hout⟩ := ordered_from_inputs.{v} ha rfl hH he hc
  obtain ⟨R,hR,hpfx⟩ := hpre p (ε/4) hp (by positivity)
  have gl : 0 < G := lt_trans (by
    have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha h.le) zero_lt_one) hG
  obtain ⟨K,B,hK,hgain⟩ := hlog G r (priceLevel R δ) gl hr (level_pos hR hδ)
  obtain ⟨U,hU,hu⟩ := hout R hR K B hK
  refine ⟨U,hU,?_⟩
  filter_upwards [hpfx,hgain] with J hx hy
  obtain ⟨η,R₁,hη,h₁,g₁⟩ := hx
  obtain ⟨ζ,R₂,hζ,h₂,g₂⟩ := hy
  refine ⟨min η ζ,max R₁ R₂,lt_min hη hζ,h₁.trans (le_max_left _ _),?_⟩
  intro Ω m P prob F comp rc z hz hA
  have hx := g₁ z (hz.trans (min_le_left _ _)) ((Set.Icc_subset_Icc
    (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hA)
  have hy := g₂ z (hz.trans (min_le_right _ _)) ((Set.Icc_subset_Icc
    (neg_le_neg (le_max_right _ _)) (le_max_right _ _)).trans hA)
  have h := z.likelihood hγ hγ'
  refine ⟨h.prob,hu h z.between.1 ?_ hx.2 hy⟩
  rw [add_sub_cancel_right]
  exact hx.1

end SHEUnified.DC30
end
#check SHEUnified.DC30.ordered_uniform
#print axioms SHEUnified.DC30.ordered_uniform
