import DS5CutBudget
import DS5TrialRun

/-! Two independently checkable scalar premises are sufficient for the
    Brownian survival reading on the positive row only, at time 2-t. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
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
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}


open DS5.Cut (CutBudget StartReading initial_of_budget)

theorem before_of_budget [F.IsComplete P] [F.IsRightContinuous]
    {J : ℕ} {fut : ℝ≥0 → Ω → E}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ξ → ℝ}
    (edit : EditsAt p n X fut θ η δ b)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hB : IsBrownianReal B Q) (budget : CutBudget p)
    (read : StartReading p δ B Q J)
    (start : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w) :
    Before.{u,w} p n X θ fut k b p₀ J :=
  ⟨⟨η,δ,edit,prof,Ξ,inferInstance,Q,inferInstance,B,hB,initial_of_budget budget read⟩,start⟩

theorem early_of_event {A₀ : Set Ω}
    (sub : A₀ ⊆ p.cut) (m₁ : MeasurableSet A₀)
    (lo : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[A₀.indicator (fun _ => (1:ℝ)) | F (p.t-h.toNNReal)] w) :
    ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w := by
  have leA : A₀.indicator (fun _ => (1:ℝ)) ≤ᵐ[P] p.cut.indicator (fun _ => (1:ℝ)) := by
    filter_upwards with w
    by_cases h₀ : w ∈ A₀
    · simp [h₀,sub h₀]
    · by_cases h₁ : w ∈ p.cut <;> simp [h₀,h₁]
  have he := condExp_mono (m:=F (p.t-h.toNNReal))
    ((integrable_const (μ:=P) (1:ℝ)).indicator m₁)
    ((integrable_const (μ:=P) (1:ℝ)).indicator (F.le _ _ p.mc)) leA
  filter_upwards [lo,he] with w hw le
  exact fun hp => (hw hp).trans le

#print axioms before_of_budget
#print axioms early_of_event
end DS5.Grid
