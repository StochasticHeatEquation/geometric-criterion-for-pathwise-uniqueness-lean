import DotBias6.ClockMarked
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
open Unified.DotTakeover.Segment
universe z

theorem stable_prefix_from_mass {α : Stable.Index} {γ δ ε B C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM α P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α.val < 2 → Bornology.IsBounded A)
      (hFull : α.val = 2 → A = univ),
      let scheme : Scheme α.val := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α.val γ
      let k := growthHeightExponent α.val γ
      let Q := Bias.law P (ratio X Y d) 2
      0 < d →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      MarkedPath D scheme γ μ X u → MarkedPath D scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ (ε/5)/2 →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have he : 0 < ε/5 := by positivity
  obtain ⟨L,hL,hc⟩ := stable_clock_on_window.{z} (B := B) (a := α) hg hg' hδ he
  have hr : BiasedShift.Range α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  obtain ⟨C,hC,hp⟩ := prefix_from_clock_and_mass.{z} (B := B) hr hCs hC4 hL hε
  refine ⟨C,hC,?_⟩
  intro Ω m P iP F fc fr D X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull scheme a k Q
    hd hμ four heat hx hy ho hmass
  have hgap := start_mass_gap hd hμ
  letI : IsProbabilityMeasure Q := (mass_bias_on_window hI.measurableSet (hA α.property.2) hξ ⟨hg,hg'⟩
    (L28Jump.of_marked hI.measurableSet hx) (L28Jump.of_marked hI.measurableSet hy) ho hd hgap).1
  have hterm : Q.real {w | B < massDifference X Y w (prefixTime J 0)} ≤ (ε/5)/2 := by
    refine (measureReal_mono ?_).trans hmass
    intro w hw
    exact ⟨_,⟨zero_le,le_rfl⟩,hw⟩
  have hclk := hc (D := D) (J := J) hξ hI hA hFull hd hgap hx hy ho hterm
  refine hp (Z := .marked D) (J := J) (δ := δ) hξ hI hA hFull
    hd hμ four heat hx hy ho ?_ (hmass.trans (by linarith))
  rw [cap_stable_clock]
  exact hclk

theorem white_prefix_from_mass {γ δ ε B C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let scheme : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      let a := growthMassExponent 2 γ
      let k := growthHeightExponent 2 γ
      let Q := Bias.law P (ratio X Y d) 2
      0 < d →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      WhitePath W scheme γ μ X u → WhitePath W scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ (ε/5)/2 →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have he : 0 < ε/5 := by positivity
  obtain ⟨L,hL,hc⟩ := white_clock_on_window.{z} (B := B) hg hg' hδ he
  have hr : BiasedShift.Range 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨C,hC,hp⟩ := prefix_from_clock_and_mass.{z} (B := B) hr hCs hC4 hL hε
  refine ⟨C,hC,?_⟩
  intro Ω m P iP F fc fr W X Y u v μ ν pi0 ip ξ d J hξ scheme a k Q
    hd hμ four heat hx hy ho hmass
  have hgap := start_mass_gap hd hμ
  letI : IsProbabilityMeasure Q := white_probability_through hx hy ho hd hgap
  have hterm : Q.real {w | B < massDifference X Y w (prefixTime J 0)} ≤ (ε/5)/2 := by
    refine (measureReal_mono ?_).trans hmass
    intro w hw
    exact ⟨_,⟨zero_le,le_rfl⟩,hw⟩
  have hclk := hc (W := W) (J := J) hξ hd hgap hx hy ho hterm
  refine hp (Z := .white W) (J := J) (δ := δ) hξ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
    hd hμ four heat hx hy ho ?_ (hmass.trans (by linarith))
  rw [cap_white_clock]
  exact hclk

#print axioms stable_prefix_from_mass
#print axioms white_prefix_from_mass
end DotBias6
