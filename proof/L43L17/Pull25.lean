import L43L17.Root25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open scoped Classical
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem post_predictable (hs : MeasurableSet[F l] S)
    (causal : ∀ r, Measurable[F r,F r] θ) (hp : Paths.PredictableField F.predictable U₀) :
    Paths.PredictableField (after F l).predictable (post S θ l U₀) := by
  let G := after F l
  have cut : MeasurableSet[G 0] S := by rw [show G = after F l from rfl,after,Shift.const,add_zero]; exact hs
  have go (r : ℝ≥0) : Measurable[G r,G r] θ := by
    rw [show G = after F l from rfl,after,Shift.const]; exact causal _
  have lift : Measurable[G.predictable,G.predictable] (Prod.map id θ) := by
    rw [measurable_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact measurableSet_predictable_singleton_bot_prod (go 0 hA)
    · intro t A hA
      exact measurableSet_predictable_Ioi_prod (go t hA)
  have live : MeasurableSet[G.predictable] {z : ℝ≥0 × Ω | z.2 ∈ S} := by
    convert (measurableSet_predictable_singleton_bot_prod (𝓕:=G) cut).union
      (measurableSet_predictable_Ioi_prod (𝓕:=G) (i:=0) cut) using 1
    ext ⟨r,w⟩
    rcases (show 0 ≤ r from bot_le).eq_or_lt with e|e
    · subst r; simp
    · simp [e,e.ne']
  let : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
  have hh := Shift.field (τ:=fun _ => l) (isStoppingTime_const F l) hp
  unfold Paths.PredictableField at hh ⊢
  exact Measurable.ite (measurable_fst live)
    (hh.comp (lift.prodMap measurable_id)) measurable_const

theorem ratio_root (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (hb : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ, 0 ≤ b x.1 z x.2)
    (he : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ, b x.1 z x.2 =
      Gate09.diff (post S id l U₀) (post S θ l U₀) x.1 z x.2) :
    Root45 P α.val T (ratio25 reg γ (post S id l U₀) (post S θ l U₀)) b := by
  have ha := zero_lt_one.trans α.property.1
  have hg := (one_div_pos.mpr ha).le.trans sol.range.1
  have hu := sol.data.predictable
  have en := (Local16.marked_regularized_bounds sol le_rfl).1.energy
  have hi := post_root tr (F.le _ _ hs) ha (amplitude_pred reg.scheme γ hu)
    (true_energy en) l T
  rw [← post_amp] at hi
  refine root_of_bound ha ?_ hi
  filter_upwards [hb,he] with z hz hw
  filter_upwards [hz,hw] with x hp h
  refine ⟨mul_nonneg (ratio25_nonneg reg hg _ _ _) hp,?_⟩
  rw [h,ratio25_mul reg hg sol.range.2.le]
  exact sub_le_self _ (NNReal.coe_nonneg _)

end DS5.RealRows.Same43
