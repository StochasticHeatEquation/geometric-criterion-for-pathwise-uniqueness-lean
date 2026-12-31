import L43L17.Audit25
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

open scoped RealInnerProductSpace Unified.Conv
open Unified.Local16 (SchemePath)

def moveMark (S : Set Ω) (θ : Ω → Ω) (G : Ω × Point → ℝ) (p : Ω × Point) : ℝ :=
  S.indicator (fun z => G (θ z,p.2)) p.1

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem move_pred {G : Ω × Point → ℝ}
    (hs : MeasurableSet[F 0] S) (causal : ∀ r, Measurable[F r,F r] θ)
    (hp : MarkedPredictable F G) : MarkedPredictable F (moveMark S θ G) := by
  have live : MeasurableSet[F.predictable] {z : ℝ≥0 × Ω | z.2 ∈ S} := by
    convert (measurableSet_predictable_singleton_bot_prod (𝓕:=F) hs).union
      (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=0) hs) using 1
    ext ⟨r,w⟩
    rcases (show 0 ≤ r from bot_le).eq_or_lt with e|e
    · subst r; simp
    · simp [e,e.ne']
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hh := Couple.marked_pred_lift (G:=F) causal hp
  unfold MarkedPredictable at hh ⊢
  simp only [moveMark,indicator]
  exact Measurable.ite (measurable_fst live) hh measurable_const

theorem move_comp {G : Ω × Point → ℝ} {E : MarkedPRM α P F}
    (hs : MeasurableSet[F 0] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ) (same : ∀ z, D.N (θ z) = D.N z)
    (he : ∀ z, E.N z = D.N z)
    (hi : Compensated E G I) : Compensated D (moveMark S θ G) (relay S θ I) := by
  have ms := F.le _ _ hs
  refine (compensated_iff (D:=D) (move_pred hs causal hi.predictable)).mpr ⟨?_,?_⟩
  · intro T
    filter_upwards [(ae_restrict_iff' ms).mp (transport_event tr (hi.localCost T))] with z hz
    by_cases e : z ∈ S
    · simpa only [spent,moveMark,indicator_of_mem e] using hz e
    · simp [spent,moveMark,indicator_of_notMem e,Stable.cost]
  · apply relay_integral (G:=G) ms tr same
    intro T ε hε
    simpa only [he] using hi.isIntegral T ε hε

def moveSpace (S : Set Ω) (θ : Ω → Ω) (M : ℝ≥0 → Ω → Conv.Space) (t : ℝ≥0) :=
  S.indicator (fun z => M t (θ z))

variable {M : ℝ≥0 → Ω → Conv.Space}

theorem move_jump {E : MarkedPRM α P F} {G : ℝ≥0 → Ω → ℝ → Conv.Space}
    (hs : MeasurableSet[F 0] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ) (same : ∀ z, D.N (θ z) = D.N z)
    (he : ∀ z, E.N z = D.N z)
    (hi : Tail.Jump Conv.basis E G 0 T univ M) :
    Tail.Jump Conv.basis D (fun t z y => S.indicator (fun w => G t (θ w) y) z)
      0 T univ (moveSpace S θ M) := by
  refine ⟨fun t => ((hi.1 t).comp (causal t)).indicator (F.mono (show 0 ≤ t from bot_le) _ hs),?_,?_⟩
  · intro z
    by_cases h : z ∈ S
    · simpa only [moveSpace,indicator_of_mem h] using hi.2.1 (θ z)
    · simp only [moveSpace,indicator_of_notMem h]
      exact IsCadlag.const
  intro i
  have h := move_comp hs tr causal same he (hi.2.2 i)
  convert h using 1
  · funext p
    by_cases h₁ : p.1 ∈ S <;> by_cases h₂ : p.2.1 ∈ Ioc (0:ℝ≥0) T <;>
      simp [moveMark,markedSlice,Tail.component,h₁,h₂]
  · funext t z
    by_cases h₁ : z ∈ S <;> simp [moveSpace,relay,h₁]

end DS5.RealRows.Same43