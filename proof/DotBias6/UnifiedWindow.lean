import DotBias6.PhysicalWindow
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

theorem physical_on_window {α γ δ ε C4 Cstart : ℝ}
    (h : BiasedShift.Range α γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F α}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α < 2 → Bornology.IsBounded A)
      (hFull : α = 2 → A = univ),
      let scheme : Scheme α := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α γ
      let k := growthHeightExponent α γ
      let Q := Bias.law P (ratio X Y d) 2
      0 < d → d < 1 →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      SchemePath Z scheme γ μ X u → SchemePath Z scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨ha,ha',hg,hg'⟩ := h
  rcases eq_or_lt_of_le ha' with hw | hs
  · have hg₂ : 1/(2:ℝ) ≤ γ := by rwa [← hw]
    obtain ⟨C,hC,hwhite⟩ := white_physical_on_window.{z} hg₂ hg' hδ hε hC4 hCs
    refine ⟨C,hC,?_⟩
    intro Ω m P iP F fc fr Z
    cases Z with
    | white W =>
      intro X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull
      have e := hFull rfl
      subst A
      exact hwhite (W := W) (J := J) (pi0 := pi0) (μ := μ) (ν := ν)
        (X := X) (Y := Y) (u := u) (v := v) (d := d) hξ
    | @marked b N => exact (b.property.2.ne hw).elim
  · let b : Stable.Index := ⟨α,ha,hs⟩
    obtain ⟨C,hC,hjump⟩ := stable_physical_on_window.{z} (α := b) hg hg' hδ hε hC4 hCs
    refine ⟨C,hC,?_⟩
    intro Ω m P iP F fc fr Z
    cases Z with
    | white W => exact (lt_irrefl _ hs).elim
    | @marked c N =>
      intro X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull
      exact hjump (D := N) (J := J) (pi0 := pi0) (μ := μ) (ν := ν)
        (X := X) (Y := Y) (u := u) (v := v) (d := d) hξ hI hA hFull

theorem bias_prefix_on_window {α γ δ ε Cm C4 Cstart : ℝ}
    (h : BiasedShift.Range α γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F α}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α < 2 → Bornology.IsBounded A)
      (hFull : α = 2 → A = univ),
      let scheme : Scheme α := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α γ
      let k := growthHeightExponent α γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      SchemePath Z scheme γ μ X u → SchemePath Z scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨C,hC,hp⟩ := physical_on_window.{z} h hδ hε hC4 hCs
  obtain ⟨ha,ha',_,hg'⟩ := h
  obtain ⟨J₀,hJ⟩ := small_mass_eventual hCm (growthMassExponent_pos ha ha' hg')
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P iP F fc fr Z X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull scheme a k Q
    hj hd hm hμ four heat hx hy ho
  exact hp (Z := Z) (J := J) hξ hI hA hFull hd (hm.trans_lt (hJ J hj)) hμ four heat hx hy ho

#print axioms physical_on_window
#print axioms bias_prefix_on_window
end DotBias6
