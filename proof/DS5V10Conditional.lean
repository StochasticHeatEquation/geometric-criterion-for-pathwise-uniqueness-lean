import DS5V10Window

/-! L22 OB28LocalScaledGain and the final conditional step of
    OB28LocalFixed. FixedGain and UnitGain are the unmodified V10 inputs. -/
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

def WindowGain (α γ k c C : ℝ) : Prop :=
  ∀ Cstar G : ℝ, 0 < Cstar → 0 < G →
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {J : ℕ}
        (x : SchemeCase P F α γ k c C J) (i : ℕ), 1 ≤ i → i ≤ J →
        x.ξ / (zoomSpan i)^k ≤ η → Set.Icc (-R) R ⊆ zoomSet x.A i →
        let Q := schemeLaw x
        ∀ᵐ w ∂Q, (∀ t ≤ 2, 0 < massDifference x.X x.Y w t) →
          normalized x.X x.Y (meshTime J i) squareCost w ≠ ∞ →
          zoomProfile x.X x.Y J i w ≤ Cstar → zoomHeight x.Y J i k w ≤ Cstar →
          m0 ≤ massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) →
          massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) ≤ z →
          G ≤ Q[actualGain x.X x.Y J K i | F (meshTime J i)] w

theorem windowTransfer (hk : 0 ≤ k) (hc : 0 < c) (h : WindowGain.{v} α γ k c C)
    (G r D : ℝ) (hG : 0 < G) (hr : 0 < r) (hD : 0 < D) :
    ∃ K B : ℝ, 1 ≤ K ∧ smallWindow.{v} α γ k c C (fun x => schemeGain G r D K B x) := by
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
  have hspec (i : ℕ) : ∀ᵐ w ∂schemeLaw x,
      (∀ u ≤ 2, 0 < massDifference x.X x.Y w u) → 1 ≤ i → i ≤ J →
      normalized x.X x.Y (meshTime J i) squareCost w ≠ ∞ →
      scaleTest x.X x.Y x.d (momentAt x.X x.Y J squareCost) (heightAt x.Y J k)
        J (k+1/2) D (upperBarrier (k+1/2) z) r w i →
      G ≤ (schemeLaw x)[actualGain x.X x.Y J K i | F (meshTime J i)] w := by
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

open Unified.TerminalInterval

theorem windowConditional (ha : RootAux.Admissible α γ)
    (h : FixedGain.{v} α γ k) : WindowGain.{v} α γ k c C := by
  intro Cstar G hc hg
  obtain ⟨K,z,hk,hz,hu,g⟩ := h Cstar G hc hg
  refine ⟨K,z,hk,hz,hu,?_⟩
  intro m0 hm hl
  obtain ⟨η,R,hη,hR,a⟩ := g m0 hm hl
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P prob F fc fr J x i hi hj hξ hA Q
  obtain ⟨D,hB,hf,hx,hy⟩ := x.same_driver ha.3 ha.4
  let b : Strong.Fixed α := ⟨x.ξ,x.hξ,x.A,x.interval,hB,hf⟩
  let s := meshTime J i
  let t := meshTime J (i-1)
  have hs : s ≤ t := by
    rw [show s = node J i from mesh_time_node _ _,show t = node J (i-1) from mesh_time_node _ _]
    exact node_anti J (Nat.sub_le i 1)
  have ht : t ≤ 2 := by unfold t; rw [mesh_time_node]; exact node_le _ _
  have l := x.likelihood ha.3 ha.4
  obtain ⟨E,me,ρ,pr,f,R₀,N,r⟩ := readers D b ha s
  have hread := deterministic_read r hx hy l x.pos (show 1 ≤ K by linarith) hs ht
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hh := l.expected_actual J K
  filter_upwards [hread,ac.ae_le x.ordered,hh] with w hw ho e hpos fin profile height lo up
  have hp := hpos s (hs.trans ht)
  obtain ⟨U,V,p,q,hp',hq',eq⟩ := hw hp
  have e' := e i
  change G ≤ (Bias.law P (ratio x.X x.Y x.d) 2)[actualGain x.X x.Y J K i | F (meshTime J i)] w
  rw [← e']
  change G ≤ (massLaw P x.X x.Y x.d)[inc K x.X x.Y x.d (node J i) (node J (i-1)) | F (node J i)] w
  rw [← mesh_time_node J i, ← mesh_time_node J (i-1),eq,
    show t - s = meshScale i from step_span hi hj]
  exact a D b _ _ U V p q i hi hp' hq' (ho s (hs.trans ht)) hp hξ hA fin profile height lo up

#print axioms windowTransfer
#print axioms windowConditional
end DS5.V10
