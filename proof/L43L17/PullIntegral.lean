import L43L17.Meet
import L43L17.Pull25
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

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0} {A₀ : ℝ}

def relay (S : Set Ω) (θ : Ω → Ω) (J : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) :=
  S.indicator (fun z => J r (θ z))

def relayField (S : Set Ω) (θ : Ω → Ω) (G : ℝ≥0 → Ω → ℝ → ℝ)
    (r : ℝ≥0) (z : Ω) (y : ℝ) := S.indicator (fun w => G r (θ w) y) z

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem relay_pred (hs : MeasurableSet[F 0] S) (causal : ∀ r, Measurable[F r,F r] θ)
    (hp : PredictableField F u) : PredictableField F (relayField S θ u) := by
  have live : MeasurableSet[F.predictable] {z : ℝ≥0 × Ω | z.2 ∈ S} := by
    convert (measurableSet_predictable_singleton_bot_prod (𝓕:=F) hs).union
      (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=0) hs) using 1
    ext ⟨r,w⟩
    rcases (show 0 ≤ r from bot_le).eq_or_lt with e|e
    · subst r; simp
    · simp [e,e.ne']
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hh := Couple.white_pred (G:=F) causal hp
  unfold PredictableField at hh ⊢
  simp only [relayField,indicator]
  exact Measurable.ite (measurable_fst live) hh measurable_const

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem relay_integral {G : Ω × Point → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hs : MeasurableSet S) (tr : Transport P S θ)
    (same : ∀ z, D.N (θ z) = D.N z)
    (hi : Stable.IsIntegral D (fun z x => G (z,x)) J) :
    Stable.IsIntegral D (fun z x => S.indicator (fun w => G (θ w,x)) z) (relay S θ J) := by
  intro T ε hε
  obtain ⟨K,hK⟩ := tr.dom
  have hl := ENNReal.Tendsto.const_mul (a:=(K:ℝ≥0∞)) (hi T ε hε) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) ?_
  intro n
  let B := {z | ∃ t ≤ T, ε < |primitive α (D.N z) (fun x => G (z,x)) n t - J t z|}
  have h₁ : P ((θ ⁻¹' B) ∩ S) ≤ (K:ℝ≥0∞) * P B := by
    rw [← Measure.restrict_apply' hs]
    exact (Measure.le_map_apply tr.meas B).trans (hK B)
  refine le_trans (measure_mono ?_) h₁
  rintro z ⟨r,hr,hz⟩
  by_cases e : z ∈ S
  · refine ⟨⟨r,hr,?_⟩,e⟩
    rw [same z]
    simpa only [indicator_of_mem e,relay] using hz
  · simp [relay,indicator_of_notMem e,primitive,clipMark] at hz
    exact False.elim (hε.asymm hz)

theorem relay_physical (hs : MeasurableSet[F 0] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ) (same : ∀ z, D.N (θ z) = D.N z)
    (hi : stable45 D u I) : stable45 D (relayField S θ u) (relay S θ I) := by
  have ms := F.le _ _ hs
  change Compensated D (FarPair.mark (baseMark u)) I at hi
  refine (compensated_iff (D:=D) (mark_pred (relay_pred hs causal (unmark hi.predictable)))).mpr
    ⟨?_,?_⟩
  · intro T
    filter_upwards [(ae_restrict_iff' ms).mp (transport_event tr (hi.localCost T))] with z hz
    by_cases e : z ∈ S
    · simpa only [spent,FarPair.mark,baseMark,relayField,indicator_of_mem e] using hz e
    · simp [spent,FarPair.mark,baseMark,relayField,indicator_of_notMem e,Stable.cost]
  · have h := relay_integral (G:=FarPair.mark (baseMark u)) ms tr same hi.isIntegral
    have eq : (fun z x => FarPair.mark (baseMark (relayField S θ u)) (z,x)) =
        fun z x => S.indicator (fun w => FarPair.mark (baseMark u) (θ w,x)) z := by
      funext z x
      by_cases e : z ∈ S <;> simp [FarPair.mark,baseMark,relayField,e]
    rw [eq]
    exact h

end DS5.RealRows.Same43
