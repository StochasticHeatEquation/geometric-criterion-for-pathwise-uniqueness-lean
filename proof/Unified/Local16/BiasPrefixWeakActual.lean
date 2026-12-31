import Unified.Local16.BiasPrefixWeakBase

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

def growthHeightExponent (α γ : ℝ) : ℝ := (3-α)/(2*(α-α*γ))
theorem growthMassExponent_pos {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2) (hg : γ < 1) :
    0 < growthMassExponent α γ := by
  unfold growthMassExponent
  have h : 0 < α-α*γ := by nlinarith [mul_pos (by linarith : 0 < α) (by linarith : 0 < 1-γ)]
  have hh : 0 < 3-α := by linarith
  positivity

def biasPrefixGood {Ω : Type*} (X Y : Paths.Process Ω) (J : ℕ) (k a δ C : ℝ) : Set Ω :=
  {w | w ∉ massExceeds X Y 0 (prefixTime J 0) C ∧
    ∀ n, 1 ≤ n → n ≤ J →
      (∑ i ∈ Finset.Ioc 0 n, (profileMoment X Y J i w+
        log (1+biasLowHeight Y J k i (prefixTime J i) w))) ≤
        C*(n+1+prefixPenalty (fun t w => massDifference X Y w t) J a δ w)}

theorem biasPrefixGood_upgrade {Ω : Type*} {X Y : Paths.Process Ω} {J : ℕ} {k a δ C B G : ℝ}
    (hC : C ≤ G) (hB : B ≤ G) :
    {w | w ∉ massExceeds X Y 0 (prefixTime J 0) B ∧
      ∀ n, 1 ≤ n → n ≤ J →
        (∑ i ∈ Finset.Ioc 0 n, (profileMoment X Y J i w+
          log (1+biasLowHeight Y J k i (prefixTime J i) w))) ≤
          C*(n+1+prefixPenalty (fun t w => massDifference X Y w t) J a δ w)} ⊆
      biasPrefixGood X Y J k a δ G := by
  rintro w ⟨hm,h⟩
  refine ⟨?_,?_⟩
  · rintro ⟨t,ht,he⟩; exact hm ⟨t,ht,hB.trans_lt he⟩
  · intro n hn hj
    exact (h n hn hj).trans (mul_le_mul_of_nonneg_right hC (by have := prefixPenalty_nonneg (fun t w => massDifference X Y w t) J a δ w; positivity))

theorem stable_bias_prefix_weak_of_segment {α : Stable.Index} {γ δ ε Cm C4 Cstart c K e : ℝ} {D₄ : ℝ≥0∞}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hc : 0 < c) (hK : 0 < K) (he : 0 < e) (he' : e < 1) (hk : 2*K*e ≤ 1) (hD : D₄ ≠ ∞) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM α P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α.val < 2 → Bornology.IsBounded A)
      (hFull : α.val = 2 → A = univ),
      let scheme : Scheme α.val := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α.val γ
      let k := growthHeightExponent α.val γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      MarkedPath D scheme γ μ X u → MarkedPath D scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      SegmentFourthInput Q F Y (stableGrowthClock α A ξ γ X Y u v) J k c K e D₄ →
      Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε := by
  let a := growthMassExponent α.val γ
  let k := growthHeightExponent α.val γ
  obtain ⟨J₀,hJ₀⟩ := small_mass_eventual hCm (growthMassExponent_pos α.property.1 α.property.2.le hg')
  obtain ⟨B,hB,htight⟩ := jump_mass_tight_weak hg hg' (ε := ε/10) (by linarith)
  obtain ⟨Cc,hCc,hclock⟩ := stable_biased_prefix_clock_weak (B := B) (ε := ε/5) hg hg' hδ (by linarith)
  obtain ⟨Cp,hCp,hpref⟩ := bias_prefix_prob.{v} (k := k) (C₀ := 2*Cstart) (C₄ := C4)
    (Cclock := Cc) (B := B) hc hK he he' hk (by positivity) hC4 hCc hD hε
  refine ⟨J₀,max Cp B,le_max_of_le_left hCp,?_⟩
  intro Ω m P pr F fc fr D X Y u v μ ν pi0 ppi ξ d A J hξ hI hA hFull scheme a' k' Q hJ hd hdub starts four heat hx hy ho seg
  have hd' := hdub.trans_lt (hJ₀ J hJ)
  have hdMass := start_mass_gap hd starts
  have ht := htight hξ hI hA hFull hd hd' hdMass hx hy ho
  have hM := hI.measurableSet
  have hmc := stable_mass_change_l28 hM (hA α.property.2) hξ ⟨hg,hg'⟩
    (L28Jump.of_marked hM hx) (L28Jump.of_marked hM hy) ho hd hdMass 2
  letI : IsProbabilityMeasure Q := hmc.probability
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t :=
    hmc.lower.mono fun w ⟨r,hr,hh⟩ t ht => hr.trans_le (hh t ht).1
  have mono : ∀ᵐ w ∂Q, Monotone (fun t => stableGrowthClock α A ξ γ X Y u v t w) := by
    have pc := (log_constants α).1.trans_le (log_constants α).2
    filter_upwards [hmc.bracket_paths] with w hw s t hst
    exact le_of_mul_le_mul_left (hw.2 hst) pc
  have hi := initial_fourth_bound hd ac starts hx.data.initial hy.data.initial four
  have hs := prefix_start_height_bound ac hy.data.initial hCs heat
  have ht₁ := mass_tight_to_v0 (by linarith : 0 ≤ ε/10) (J := J) ht
  have ht₂ := mass_tight_to_cut (by linarith : 0 ≤ ε/10) (J := J) ht
  have hc' := hclock (J := J) hξ hI hA hFull hd hdMass hx hy ho (by linarith)
  have res := hpref (a := a') (δ := δ) (J := J) hx.data.adapted hy.data.adapted ho ac hmc.heat pos hi hs mono seg hc' (by linarith)
  exact (measureReal_mono (Set.compl_subset_compl.mpr (biasPrefixGood_upgrade (le_max_left Cp B) (le_max_right Cp B)))).trans res

end Unified.Local16
#print axioms Unified.Local16.stable_bias_prefix_weak_of_segment
#check @Unified.Local16.stable_bias_prefix_weak_of_segment
