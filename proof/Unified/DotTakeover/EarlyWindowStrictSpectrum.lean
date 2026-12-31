import Unified.DotTakeover.EarlyWindowSampling
import Unified.DotTakeover.OrdinaryWindowStrictSpectrum

/-! The early event on the original stopped sampling systems.
Both bounds use the very same spectral witness as the ordinary window.
Neither the bound on the canonical power law nor a sign or range
condition on its eigenvalue is an input to the strict entries. -/
noncomputable section
universe u v
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open Unified.DotTakeover.OrdinaryWindowActual (canonical_spectral_of_paper_witness)
open Unified.Local16.Bias
set_option maxHeartbeats 1800000

/-- All fixed windows, with the constant chosen before the physical
systems, the log caps and the gain bound. The same vanishing error works
for every D0 and i, and the index threshold may depend on D0 and i. -/
def PaperEarlyWhite (γ ρ : ℝ) : Prop :=
  ∀ {σ H0 c0 C0 : ℝ}, 0 < σ → σ < ρ →
    2*σ + SHEClosed.Joint.scaling 2 γ/2 < 1 →
    1 ≤ H0 → 0 < c0 → 0 < C0 →
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type u} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {ν : ℕ → FM} {π₀ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → Strong.Fixed 2} {d K : ℕ → ℝ}
      {W : ∀ n, WhiteNoise (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, 0 < d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ D0 : ℝ, 1 ≤ D0 → ∀ i : ℕ, 2 ≤ i →
      let h := ((2:ℝ)^i)⁻¹
      let u := h / D0
      ∀ᶠ n in atTop,
        let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
        let E := fun t x : ℝ => {ω |
          HeatStart.evolve (Y n (t-h+u).toNNReal ω) (H0*u) x ≤ C0*u^k ∧
          c0*u^(k+1/2) ≤ (Y n (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
        (∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
          ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂Q) ≤ M*(1+G)*u^σ + e n

theorem white_early_from_paper_witness {γ ρ : ℝ}
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ → ℝ} {Gp : Measure ℝ → ℝ}
    (ha : RootAux.Admissible 2 γ)
    (wp : SHEUnified.Group12.PaperWitness.{v} 2 γ Kp ρ Hp Gp) :
    PaperEarlyWhite.{u} γ ρ := by
  obtain ⟨A,_,upperBound⟩ := canonical_spectral_of_paper_witness ha wp
  have hρ : ρ < 1/2 := wp.2.2.2.1.1.2
  intro σ H0 c0 C0 hσ hσρ hβ hH hc hC
  exact white_early_window_sampling.{u} ha hσ hσρ hρ hβ hH hc hC ⟨A,upperBound⟩

theorem white_early_strict_spectrum {γ : ℝ} (ha : RootAux.Admissible 2 γ) :
    ∃ (Kp : Unified.Local17.Physical.Law) (ρ : ℝ)
      (Hp : FiniteMeasure ℝ → ℝ) (Gp : Measure ℝ → ℝ),
      SHEUnified.Group12.PaperWitness.{v} 2 γ Kp ρ Hp Gp ∧ PaperEarlyWhite.{u} γ ρ := by
  obtain ⟨Kp,ρ,Hp,Gp,wp,_⟩ :=
    SHEUnified.L14Increment.strict_spectrum.{v} ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  exact ⟨Kp,ρ,Hp,Gp,wp,white_early_from_paper_witness.{u,v} ha wp⟩

/-- All fixed windows, with the constant chosen before the physical
systems, the log caps and the gain bound. The same vanishing error works
for every D0 and i, and the index threshold may depend on D0 and i. -/
def PaperEarlyMarked (δ : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∀ {σ H0 c0 C0 : ℝ}, 0 < σ → σ < ρ →
    2*σ + SHEClosed.Joint.scaling δ.val γ/2 < 1 →
    1 ≤ H0 → 0 < c0 → 0 < C0 →
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type u} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {ν : ℕ → FM} {π₀ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → Strong.Fixed δ.val} {d K : ℕ → ℝ}
      {D : ∀ n, Stable.MarkedPRM δ (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (B n).A) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, 0 < d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ D0 : ℝ, 1 ≤ D0 → ∀ i : ℕ, 2 ≤ i →
      let h := ((2:ℝ)^i)⁻¹
      let u := h / D0
      ∀ᶠ n in atTop,
        let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
        let E := fun t x : ℝ => {ω |
          HeatStart.evolve (Y n (t-h+u).toNNReal ω) (H0*u) x ≤ C0*u^k ∧
          c0*u^(k+1/2) ≤ (Y n (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
        (∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
          ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂Q) ≤ M*(1+G)*u^σ + e n

theorem marked_early_from_paper_witness (δ : Stable.Index) {γ ρ : ℝ}
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ → ℝ} {Gp : Measure ℝ → ℝ}
    (ha : RootAux.Admissible δ.val γ)
    (wp : SHEUnified.Group12.PaperWitness.{v} δ.val γ Kp ρ Hp Gp) :
    PaperEarlyMarked.{u} δ γ ρ := by
  obtain ⟨A,_,upperBound⟩ := canonical_spectral_of_paper_witness ha wp
  have hρ : ρ < 1/2 := wp.2.2.2.1.1.2
  intro σ H0 c0 C0 hσ hσρ hβ hH hc hC
  exact marked_early_window_sampling.{u} δ ha hσ hσρ hρ hβ hH hc hC ⟨A,upperBound⟩

theorem marked_early_strict_spectrum (δ : Stable.Index) {γ : ℝ} (ha : RootAux.Admissible δ.val γ) :
    ∃ (Kp : Unified.Local17.Physical.Law) (ρ : ℝ)
      (Hp : FiniteMeasure ℝ → ℝ) (Gp : Measure ℝ → ℝ),
      SHEUnified.Group12.PaperWitness.{v} δ.val γ Kp ρ Hp Gp ∧ PaperEarlyMarked.{u} δ γ ρ := by
  obtain ⟨Kp,ρ,Hp,Gp,wp,_⟩ :=
    SHEUnified.L14Increment.strict_spectrum.{v} ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  exact ⟨Kp,ρ,Hp,Gp,wp,marked_early_from_paper_witness.{u,v} δ ha wp⟩

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.white_early_from_paper_witness
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.white_early_strict_spectrum
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.marked_early_from_paper_witness
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.marked_early_strict_spectrum
