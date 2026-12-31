import DS5V10Case

/-! L22 OrderedWindow with the actual SchemeCase. All quantifiers,
    threshold intersections, mesh constants and events are retained. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Unified.Local16 Unified.Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.DC30
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 3000000
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}
open Finset SHEUnified.Group09

def schemeLaw (z : SchemeCase P F α γ k c C J) :=
  Local16.Bias.law P (Local16.ratio z.X z.Y z.d) 2

def schemePrefix (p R ε : ℝ) (z : SchemeCase P F α γ k c C J) : Prop :=
  let V := momentAt z.X z.Y J squareCost
  let L := heightAt z.Y J k
  (schemeLaw z).real (prefixEvent z.X z.Y V L J (k+1/2) p R)ᶜ ≤ ε ∧
  (∀ᵐ w ∂schemeLaw z, ∀ i ≤ J, Local16.normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞)

def schemeGain (G r D K B : ℝ) (z : SchemeCase P F α γ k c C J) : Prop :=
  let V := momentAt z.X z.Y J squareCost
  let L := heightAt z.Y J k
  let Q := schemeLaw z
  ∀ᵐ w ∂Q, (∀ u ≤ 2, 0 < Local16.massDifference z.X z.Y w u) →
    ∀ i : ℕ, 1 ≤ i → i ≤ J →
    Local16.normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞ →
    scaleTest z.X z.Y z.d V L J (k+1/2) D B r w i →
    G ≤ Q[actualGain z.X z.Y J K i | F (meshTime J i)] w

def schemeOutput (H ε R : ℝ) (z : SchemeCase P F α γ k c C J) : Prop :=
  IsProbabilityMeasure (schemeLaw z) ∧
    1-ε ≤ (schemeLaw z).real {w | ∀ u ∈ Set.Icc 0 (1-(meshScale J : ℝ)),
      R⁻¹ * ((meshScale J : ℝ)+u)^H ≤ SHEUnified.DC30.size z.X z.Y w u ∧ SHEUnified.DC30.size z.X z.Y w u ≤ R}

def smallWindow (α γ k c C : ℝ)
    (T : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, SchemeCase P F α γ k c C J → Prop) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      (z : SchemeCase P F α γ k c C J), z.ξ ≤ η → Set.Icc (-R) R ⊆ z.A → T z

/-- Conditional downstream theorem. Both bounds are quantified uniformly
on the original starts and the same driver. For each fixed h the two
regularization windows are intersected before instantiating any start. -/
theorem uniformOfBounds {H ε : ℝ} (hγ : 1/α ≤ γ) (hγ' : γ < 1)
    (hc : 0 < c) (ha : 0 ≤ k+1/2) (hH : k+1/2 < H) (he : 0 < ε)
    (hpre : ∀ p e : ℝ, 0 < p → 0 < e →
      ∃ R : ℝ, 0 ≤ R ∧ smallWindow.{v} α γ k c C (fun z => schemePrefix p R e z))
    (hlog : ∀ G r D : ℝ, 0 < G → 0 < r → 0 < D →
      ∃ K B : ℝ, 1 ≤ K ∧ smallWindow.{v} α γ k c C (fun z => schemeGain G r D K B z)) :
    ∃ U : ℝ, 0 < U ∧ smallWindow.{v} α γ k c C (fun z => schemeOutput H ε U z) := by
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

theorem allRegularizations
    (T : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, SchemeCase P F α γ k c C J → Prop)
    (J₀ : ℕ) (h : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, J₀ ≤ J → ∀ z : SchemeCase P F α γ k c C J, T z) :
    smallWindow.{v} α γ k c C T := by
  filter_upwards [eventually_ge_atTop J₀] with J hj
  exact ⟨1,0,one_pos,le_rfl,fun z _ _ => h hj z⟩

#print axioms uniformOfBounds
#print axioms allRegularizations
end DS5.V10
