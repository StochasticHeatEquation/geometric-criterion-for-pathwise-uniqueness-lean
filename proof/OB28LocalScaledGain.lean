import OB28LocalScale
import OB28LocalPrefix

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

/-- Conditional form after restarting and scaling a mesh interval to
length 2. Cstar and G are chosen before K,z. The regularization cutoff
may depend on the lower bound m0 only after K,z have been fixed. -/
def ScaledGain (α γ k c C : ℝ) : Prop :=
  ∀ Cstar G : ℝ, 0 < Cstar → 0 < G →
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {J : ℕ}
        (x : OrderedCase P F α γ k c C J) (i : ℕ), 1 ≤ i → i ≤ J →
        x.ξ / (zoomSpan i)^k ≤ η → Set.Icc (-R) R ⊆ zoomSet x.A i →
        let Q := tilted x
        ∀ᵐ w ∂Q, (∀ t ≤ 2, 0 < massDifference x.X x.Y w t) →
          normalized x.X x.Y (meshTime J i) squareCost w ≠ ∞ →
          zoomProfile x.X x.Y J i w ≤ Cstar → zoomHeight x.Y J i k w ≤ Cstar →
          m0 ≤ massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) →
          massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) ≤ z →
          G ≤ Q[actualGain x.X x.Y J K i | F (meshTime J i)] w

theorem gain_transfer (hk : 0 ≤ k) (hc : 0 < c) (h : ScaledGain.{v} α γ k c C)
    (G r D : ℝ) (hG : 0 < G) (hr : 0 < r) (hD : 0 < D) :
    ∃ K B : ℝ, 1 ≤ K ∧ atSmall.{v} α γ k c C (fun x => gainInputs G r D K B x) := by
  let Cstar := 2*D + 2^k * Real.exp D
  have hC : 0 < Cstar := by unfold Cstar; positivity
  obtain ⟨K,z,hK,hz,_,hp⟩ := h Cstar G hC hG
  refine ⟨K,upperBarrier (k+1/2) z,by linarith,?_⟩
  filter_upwards with J
  obtain ⟨hl,hu⟩ := lowerZoom_range (a := k+1/2) J hz hr hc
  obtain ⟨η,R,hη,hR,hg⟩ := hp _ hl hu
  have hJ := span_pos J
  refine ⟨η * zoomSpan J ^ k,R,by positivity,hR,?_⟩
  intro Ω m P prob F fc fr x hsmall hA
  have hspec (i : ℕ) : ∀ᵐ w ∂tilted x,
      (∀ u ≤ 2, 0 < massDifference x.X x.Y w u) → 1 ≤ i → i ≤ J →
      normalized x.X x.Y (meshTime J i) squareCost w ≠ ∞ →
      scaleTest x.X x.Y x.d (momentAt x.X x.Y J squareCost) (heightAt x.Y J k)
        J (k+1/2) D (upperBarrier (k+1/2) z) r w i →
      G ≤ (tilted x)[actualGain x.X x.Y J K i | F (meshTime J i)] w := by
    by_cases hi : 1 ≤ i ∧ i ≤ J
    · obtain ⟨_,hx,hbox⟩ := zoom_regularization hi.2 hk x.hξ hsmall hA
      filter_upwards [hg x i hi.1 hi.2 hx hbox] with w hw
      intro hpos hlo hhi hfin hs
      obtain ⟨h1,h2,h3,h4⟩ := hs
      obtain ⟨hl',hu'⟩ := zoom_mass_bounds (by positivity : 0 ≤ k+1/2) hz hr hc x.between.1 i h3 h4
      refine hw hpos hfin ?_ ?_ hl' hu'
      · rw [zoom_profile_eq]
        exact (mul_le_mul_of_nonneg_left h1.le (by norm_num : (0:ℝ) ≤ 2)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [zoom_height_eq]
        exact (mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self _ zero_le_one))
          (by positivity : (0:ℝ) ≤ 2^k)).trans (le_add_of_nonneg_left (by positivity))
    · exact ae_of_all _ fun w _ lo up => (hi ⟨lo,up⟩).elim
  filter_upwards [ae_all_iff.mpr hspec] with w hw hpos i
  exact hw i hpos

end SHEUnified.DC30
end
#check SHEUnified.DC30.gain_transfer
#print axioms SHEUnified.DC30.gain_transfer
