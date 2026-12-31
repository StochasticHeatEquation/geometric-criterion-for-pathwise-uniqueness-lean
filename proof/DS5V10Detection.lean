import DS5DetectionPhysical
import DS5StableDetection
import DS5V10Physical

/-! Original application statements reduced to the unaltered UnitGain of L22. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
open DS5.Grid SHEUnified.DC30
namespace DS5.V10
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open scoped BoundedContinuousFunction
variable {I : Type*} [Countable I]
  {Δ : Type*} [mΔ : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}
universe v
variable {σ : ℝ} {ξ₀ R₀ : ℝ → ℝ}
variable {F₀ : Filtration ℝ≥0 mΔ}

variable [F₀.IsComplete Q] [F₀.IsRightContinuous] {u₀ : Paths.Field Δ}
  {W₀ : WhiteNoise Q F₀} {N₀ : MarkedPRM j Q F₀}


open DS5.Ordered
variable {ρ : ℝ}

set_option maxHeartbeats 3600000 in
theorem white_detect_of_gain
    (hγ : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    (power : k = (3-2)/(2*(2-2*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A)
    (hr : k + ρ < 1) (gain : UnitGain.{0} 2 γ) :
    ∃ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R ∧ 0 < η ∧ 1 ≤ K₀ ∧
      (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) ∧
    ∀ K ≥ K₀, ∀ {hk : 0 < K} {D : ℝ} (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
      (Xₙ : ∀ i, Paths.Process (Z i).Ω)
      (Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (V : ∀ i, GaussianAt (Z i)) {L : ℝ≥0} {p₀ m₀ σ : ℝ},
    0 < p₀ → 0 < m₀ → 0 < σ → Tendsto (fun i => (Z i).h) atTop (𝓝 0) →
    (∀ i, (Z i).h < min σ η →
      WhiteExperiment (Z i) (Xₙ i) (Tₙ i) (V i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ) →
    (∀ i, (Z i).h < min σ η → Rectangle (Z i) (Tₙ i) L m₀) →
    Gaussian.Solution W₀ γ μ Y₀ u₀ →
    AtTwo Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; whiteCode (V i))
      Q Y₀ (whiteCode W₀) →
    detected Q (whiteInput W₀) Y₀ ∧
      WhiteSeparation.{v} γ μ ∧ ¬ Gaussian.PathwiseUnique.{v} γ μ := by

  have he : k = growthHeightExponent 2 γ := power
  have hh : growthHeightExponent 2 γ + 1/2 < H := by rw [← he,← scale]; exact hH
  have hc : growthHeightExponent 2 γ + ρ < 1 := by rw [← he]; exact hr
  have g := white_growth hγ.1 hγ.2 hc hb hA hh gain
  rw [← he] at g
  exact DS5.Grid.white_detection (hq:=hq) hγ power scale hH hβ hb hA g

set_option maxHeartbeats 3600000 in
theorem marked_detect_of_gain
    (hγ : 1 / j.val ≤ γ ∧ γ < 1)
    (power : k = (3-j.val)/(2*(j.val-j.val*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A)
    (hr : k + ρ < 1) (gain : UnitGain.{0} j.val γ) :
    ∃ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R ∧ 0 < η ∧ 1 ≤ K₀ ∧
      (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) ∧
    ∀ K ≥ K₀, ∀ {hk : 0 < K} {D : ℝ} (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
      (Xₙ : ∀ i, Paths.Process (Z i).Ω)
      (Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (N : ∀ i, PoissonAt j (Z i)) {L : ℝ≥0} {p₀ m₀ σ B₀ : ℝ},
    0 < p₀ → 0 < m₀ → 0 < σ → Tendsto (fun i => (Z i).h) atTop (𝓝 0) →
    (∀ i, (Z i).h < min σ η →
      MarkExperiment (Z i) (Xₙ i) (Tₙ i) (N i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ B₀ μ) →
    (∀ i, (Z i).h < min σ η → Rectangle (Z i) (Tₙ i) L m₀) →
    LocalSolution N₀ γ μ Y₀ u₀ →
    MassLimit Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i))
      Q Y₀ (jumpCode N₀) →
    detected Q (augment Q (allCounts N₀)) Y₀ ∧
      JumpSeparation.{v} j γ μ ∧ ¬ JumpPathwiseUnique.{v} j γ μ := by

  have he : k = growthHeightExponent j.val γ := power
  have hh : growthHeightExponent j.val γ + 1/2 < H := by rw [← he,← scale]; exact hH
  have hc : growthHeightExponent j.val γ + ρ < 1 := by rw [← he]; exact hr
  have g := mark_growth (j:=j) hγ.1 hγ.2 hc hb hA hh gain
  rw [← he] at g
  exact DS5.Grid.marked_mass_detection (hq:=hq) hγ power scale hH hβ hb hA g

#print axioms white_detect_of_gain
#print axioms marked_detect_of_gain
end DS5.V10
