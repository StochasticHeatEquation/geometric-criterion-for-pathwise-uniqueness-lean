import DS5Experiment

/-! Detection and separation from the physical ordered-growth estimate at
    the origin, actual trial families and the time-two joint limit. All
    spatial translations and all finite-scale edit estimates are derived. -/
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

set_option maxHeartbeats 3600000 in
theorem white_detection
    (hγ : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    (power : k = (3-2)/(2*(2-2*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A)
    (growth : PhysicalGrowth WhiteEstimate γ b A k H) :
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
  obtain ⟨R,η,ξ₀,R₀,hR,hη,pos,prep⟩ :=
    white_prepare.{u,w} (a:=a) (β:=β) (hq:=hq) hA.le growth
  obtain ⟨K₀,hK,loss⟩ := DS5.Cut.uniform_K hq hA.le
  refine ⟨R,η,K₀,ξ₀,R₀,hR,hη,hK,pos,?_⟩
  intro K hK' hk D Z Xₙ Tₙ V L p₀ m₀ σ hp hm hs mesh data tests sol law
  refine white_application (ξ₀:=ξ₀) (R₀:=R₀) sol hγ power scale hH hβ hb hA hR hp
    (lt_min hs hη) hm (loss K hK').2 mesh V ?_ tests law
  intro i hi
  exact prep (Z i) (Xₙ i) (Tₙ i) (V i) p₀ μ (lt_min_iff.mp hi).2.le (data i hi)

set_option maxHeartbeats 3600000 in
theorem marked_detection
    (hγ : 1 / j.val ≤ γ ∧ γ < 1)
    (power : k = (3-j.val)/(2*(j.val-j.val*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A)
    (growth : PhysicalGrowth (MarkEstimate j) γ b A k H) :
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
    AtTwo Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i))
      Q Y₀ (jumpCode N₀) →
    detected Q (augment Q (allCounts N₀)) Y₀ ∧
      JumpSeparation.{v} j γ μ ∧ ¬ JumpPathwiseUnique.{v} j γ μ := by
  obtain ⟨R,η,ξ₀,R₀,hR,hη,pos,prep⟩ :=
    mark_prepare.{u,w} (a:=a) (β:=β) (hq:=hq) j hA.le growth
  obtain ⟨K₀,hK,loss⟩ := DS5.Cut.uniform_K hq hA.le
  refine ⟨R,η,K₀,ξ₀,R₀,hR,hη,hK,pos,?_⟩
  intro K hK' hk D Z Xₙ Tₙ N L p₀ m₀ σ B₀ hp hm hs mesh data tests sol law
  refine mark_application (B₀:=B₀) (ξ₀:=ξ₀) (R₀:=R₀) sol hγ power scale hH hβ hb hA hR hp
    (lt_min hs hη) hm (loss K hK').2 mesh N ?_ tests law
  intro i hi
  exact prep (Z i) (Xₙ i) (Tₙ i) (N i) p₀ B₀ μ (lt_min_iff.mp hi).2.le (data i hi)

#print axioms white_detection
#print axioms marked_detection
end DS5.Grid
