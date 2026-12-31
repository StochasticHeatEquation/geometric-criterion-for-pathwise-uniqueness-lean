import DotBias6.TightWindow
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

theorem stable_physical_on_window {α : Stable.Index} {γ δ ε C4 Cstart : ℝ}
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
      0 < d → d < 1 →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      MarkedPath D scheme γ μ X u → MarkedPath D scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have he : 0 < (ε/5)/2 := by positivity
  obtain ⟨B,_,ht⟩ := jump_mass_tight_on_window.{z} (a := α) hg hg' he
  obtain ⟨C,hC,hp⟩ := stable_prefix_from_mass.{z} (α := α) (B := B) hg hg' hδ hε hC4 hCs
  refine ⟨C,hC,?_⟩
  intro Ω m P iP F fc fr D X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull scheme a k Q
    hd hd' hμ four heat hx hy ho
  have hgap := start_mass_gap hd hμ
  letI : IsProbabilityMeasure Q := (mass_bias_on_window hI.measurableSet (hA α.property.2) hξ ⟨hg,hg'⟩
    (L28Jump.of_marked hI.measurableSet hx) (L28Jump.of_marked hI.measurableSet hy) ho hd hgap).1
  have hmass := ht (D := D) hξ hI hA hFull hd hd' hgap hx hy ho
  exact hp (D := D) (J := J) hξ hI hA hFull hd hμ four heat hx hy ho (mass_tight_to_cut he.le hmass)

theorem stable_bias_prefix_on_window {α : Stable.Index} {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have ha := growthMassExponent_pos α.property.1 α.property.2.le hg'
  obtain ⟨J₀,hJ⟩ := small_mass_eventual hCm ha
  obtain ⟨C,hC,hp⟩ := stable_physical_on_window.{z} (α := α) hg hg' hδ hε hC4 hCs
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P iP F fc fr D X Y u v μ ν pi0 ip ξ d A J hξ hI hA hFull scheme a k Q
    hj hd hm hμ four heat hx hy ho
  exact hp (D := D) (J := J) hξ hI hA hFull hd (hm.trans_lt (hJ J hj)) hμ four heat hx hy ho

theorem white_physical_on_window {γ δ ε C4 Cstart : ℝ}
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
      0 < d → d < 1 →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      WhitePath W scheme γ μ X u → WhitePath W scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have he : 0 < (ε/5)/2 := by positivity
  obtain ⟨B,_,ht⟩ := white_mass_tight_on_window.{z} hg hg' he
  obtain ⟨C,hC,hp⟩ := white_prefix_from_mass.{z} (B := B) hg hg' hδ hε hC4 hCs
  refine ⟨C,hC,?_⟩
  intro Ω m P iP F fc fr W X Y u v μ ν pi0 ip ξ d J hξ scheme a k Q
    hd hd' hμ four heat hx hy ho
  have hgap := start_mass_gap hd hμ
  letI : IsProbabilityMeasure Q := white_probability_through hx hy ho hd hgap
  have hmass := ht (W := W) hξ hd hd' hgap hx hy ho
  exact hp (W := W) (J := J) hξ hd hμ four heat hx hy ho (mass_tight_to_cut he.le hmass)

theorem white_bias_prefix_on_window {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have ha := growthMassExponent_pos (by norm_num : (1:ℝ) < 2) le_rfl hg'
  obtain ⟨J₀,hJ⟩ := small_mass_eventual hCm ha
  obtain ⟨C,hC,hp⟩ := white_physical_on_window.{z} hg hg' hδ hε hC4 hCs
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P iP F fc fr W X Y u v μ ν pi0 ip ξ d J hξ scheme a k Q
    hj hd hm hμ four heat hx hy ho
  exact hp (W := W) (J := J) hξ hd (hm.trans_lt (hJ J hj)) hμ four heat hx hy ho

#print axioms stable_physical_on_window
#print axioms stable_bias_prefix_on_window
#print axioms white_physical_on_window
#print axioms white_bias_prefix_on_window
end DotBias6
