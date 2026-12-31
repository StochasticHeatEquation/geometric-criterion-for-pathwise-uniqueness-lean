import Unified.Local16.BiasPrefixActualCompensated
import Unified.Local16.BiasPrefixScope
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v
theorem stable_bias_prefix_physical_of_compensated {α : Stable.Index} {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hComp : UniformCompensatedInput.{v} α.val γ) :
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
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨J₀,C,hC,hpref⟩ := stable_bias_prefix_weak_of_compensated (δ:=δ) (ε:=ε) hg hg' hδ hε hCm hC4 hCs hComp
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P pr F fc fr D X Y u v μ ν pi0 ppi ξ d A J hξ hI hA hFull scheme a' k' Q hJ hd hdub starts four heat hx hy ho
  have hres := hpref hξ hI hA hFull hJ hd hdub starts four heat hx hy ho
  have hdMass := start_mass_gap hd starts
  have hM := hI.measurableSet
  have hmc := stable_mass_change_l28 hM (hA α.property.2) hξ ⟨hg,hg'⟩
    (L28Jump.of_marked hM hx) (L28Jump.of_marked hM hy) ho hd hdMass 2
  letI : IsProbabilityMeasure Q := hmc.probability
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hp : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t :=
    hmc.lower.mono fun w ⟨r,hr,hh⟩ t ht => hr.trans_le (hh t ht).1
  have hi := initial_fourth_bound hd ac starts hx.data.initial hy.data.initial four
  have hfin := BiasPrefixScope.finite_profile_on_mesh (Q:=Q) (J:=J) (X:=X) (Y:=Y)
    (fun i hj => (profile_moment_sq hC4 hx.data.adapted hy.data.adapted ho ac hmc.heat hp hi hj).2.2)
  exact BiasPrefixScope.physical_good_complement hres hp hfin

theorem white_bias_prefix_physical_of_compensated {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hComp : UniformCompensatedInput.{v} 2 γ) :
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
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨J₀,C,hC,hpref⟩ := white_bias_prefix_weak_of_compensated (δ:=δ) (ε:=ε) hg hg' hδ hε hCm hC4 hCs hComp
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν pi0 ppi ξ d J hξ scheme a' k' Q hJ hd hdub starts four heat hx hy ho
  have hres := hpref hξ hJ hd hdub starts four heat hx hy ho
  have hdMass := start_mass_gap hd starts
  obtain ⟨hm,hn,hi0,hcad,hcon⟩ := DotBias6.white_ratio hx hy ho hd hdMass
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi0 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hp : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t := by
    filter_upwards [Bias.positive hm hn hcad hi0 2] with w ⟨r,hr,hh⟩ t ht
    have h := hr.trans_le (hh t ht).1
    change 0 < massDifference X Y w t / d at h
    exact (div_pos_iff.mp h).elim And.left (fun h => (hd.not_gt h.2).elim)
  have hnheat : NormalizedHeatInput Q F X Y := by
    intro s t hs ht E hE f hf
    exact DotBias6.white_normalized_heat hx hy ho hd hdMass hs ht hE hf
  have hi := initial_fourth_bound hd ac starts hx.data.initial hy.data.initial four
  have hfin := BiasPrefixScope.finite_profile_on_mesh (Q:=Q) (J:=J) (X:=X) (Y:=Y)
    (fun i hj => (profile_moment_sq hC4 hx.data.adapted hy.data.adapted ho ac hnheat hp hi hj).2.2)
  exact BiasPrefixScope.physical_good_complement hres hp hfin

end Unified.Local16
#print axioms Unified.Local16.stable_bias_prefix_physical_of_compensated
#print axioms Unified.Local16.white_bias_prefix_physical_of_compensated
#check @Unified.Local16.stable_bias_prefix_physical_of_compensated
#check @Unified.Local16.white_bias_prefix_physical_of_compensated
