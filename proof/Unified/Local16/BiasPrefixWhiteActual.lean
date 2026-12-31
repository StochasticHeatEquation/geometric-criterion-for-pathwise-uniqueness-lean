import Unified.Local16.BiasPrefixWeakActual
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

theorem white_bias_prefix_weak_of_segment_exp {γ δ ε Cm C4 Cstart c K e : ℝ} {D₄ : ℝ≥0∞}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hc : 0 < c) (hK : 0 < K) (he : 0 < e) (he' : e < 1) (hk : 2*K*e ≤ 1) (hD : D₄ ≠ ∞) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let scheme : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      let a := growthMassExponent 2 γ
      let k := growthHeightExponent 2 γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      WhitePath W scheme γ μ X u → WhitePath W scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      DotBias6.WhiteExponential Q F (DotBias6.whiteLog univ ξ γ d X Y u v 2)
        (DotBias6.whiteClock univ ξ γ X Y u v 2) 2 →
      SegmentFourthInput Q F Y (DotBias6.whiteClock univ ξ γ X Y u v 2) J k c K e D₄ →
      Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε := by
  let a := growthMassExponent 2 γ
  let k := growthHeightExponent 2 γ
  obtain ⟨J₀,hJ₀⟩ := small_mass_eventual hCm (growthMassExponent_pos (by norm_num) le_rfl hg')
  obtain ⟨B,hB,htight⟩ := white_mass_tight_weak hg hg' (ε := ε/10) (by linarith)
  obtain ⟨Cc,hCc,hclock⟩ := white_biased_prefix_clock_weak_of_exp (B := B) (ε := ε/5) hg hg' hδ (by linarith)
  obtain ⟨Cp,hCp,hpref⟩ := bias_prefix_prob.{v} (k := k) (C₀ := 2*Cstart) (C₄ := C4)
    (Cclock := Cc) (B := B) hc hK he he' hk (by positivity) hC4 hCc hD hε
  refine ⟨J₀,max Cp B,le_max_of_le_left hCp,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν pi0 ppi ξ d J hξ scheme a' k' Q hJ hd hdub starts four heat hx hy ho exp seg
  have hd' := hdub.trans_lt (hJ₀ J hJ)
  have hdMass := start_mass_gap hd starts
  have ht := htight hξ hd hd' hdMass hx hy ho
  obtain ⟨hm,hn,hi0,hcad,hcon⟩ := DotBias6.white_ratio hx hy ho hd hdMass
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi0 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t := by
    filter_upwards [Bias.positive hm hn hcad hi0 2] with w ⟨r,hr,hh⟩ t ht
    have h := hr.trans_le (hh t ht).1
    change 0 < massDifference X Y w t / d at h
    exact (div_pos_iff.mp h).elim And.left (fun h => (hd.not_gt h.2).elim)
  have hclock_actual := DotBias6.white_clock_actual hx hy ho hd hdMass 2
  have mono : ∀ᵐ w ∂Q, Monotone (fun t => DotBias6.whiteClock univ ξ γ X Y u v 2 t w) := by
    filter_upwards [hclock_actual.2.2.1] with w hw s t hst
    unfold DotBias6.whiteClock realEnergy
    exact ENNReal.toReal_mono (hw t) (pathEnergy_mono _ _ (min_le_min_right 2 hst))
  have hnheat : NormalizedHeatInput Q F X Y := by
    intro s t hs ht E hE f hf
    exact DotBias6.white_normalized_heat hx hy ho hd hdMass hs ht hE hf
  have hi := initial_fourth_bound hd ac starts hx.data.initial hy.data.initial four
  have hs := prefix_start_height_bound ac hy.data.initial hCs heat
  have ht₁ := mass_tight_to_v0 (by linarith : 0 ≤ ε/10) (J := J) ht
  have ht₂ := mass_tight_to_cut (by linarith : 0 ≤ ε/10) (J := J) ht
  have hc' := hclock (J := J) hξ hd hdMass hx hy ho exp (by linarith)
  have res := hpref (a := a') (δ := δ) (J := J) hx.data.adapted hy.data.adapted ho ac hnheat pos hi hs mono seg hc' (by linarith)
  exact (measureReal_mono (Set.compl_subset_compl.mpr (biasPrefixGood_upgrade (le_max_left Cp B) (le_max_right Cp B)))).trans res
end Unified.Local16
#print axioms Unified.Local16.white_bias_prefix_weak_of_segment_exp
#check @Unified.Local16.white_bias_prefix_weak_of_segment_exp
