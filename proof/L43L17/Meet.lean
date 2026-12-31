import L43L17.SiteBase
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

/-- Both marks use the same restart time, filtration and sample. -/
def multiplier (reg : Fixed α.val) (γ : ℝ) (S : Set Ω) (θ : Ω → Ω) (l : ℝ≥0)
    (U : Paths.Field Ω) :=
  ratio25 reg γ (post S id l U) (post S θ l U)

def change (S : Set Ω) (θ : Ω → Ω) (l : ℝ≥0) (U : Paths.Field Ω) :=
  Gate09.diff (post S id l U) (post S θ l U)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem same_gap {M : ℝ≥0 → Ω → ℝ}
    (ord : ∀ᵐ z ∂P, ∀ r, (afterCut S Z l id r z).toMeasure ≤ (afterCut S Z l θ r z).toMeasure)
    (hs : MeasurableSet S) (tr : Transport P S θ)
    (hc : ∀ᵐ z ∂P, IsCadlag (fun r => Z r z))
    (he : ∀ r ≤ T, Y r =ᵐ[P] actualGap S Z l θ r)
    (hm : ∀ r ≤ T, mass Y r =ᵐ[P] M r)
    (hr : ∀ᵐ z ∂P, IsCadlag (fun r => M r z)) :
    ∀ᵐ z ∂P, ∀ r ≤ T, M r z = gapAt S Z l θ id r z := by
  have rr : Right P 0 T M := hr.mono fun _ hz t _ =>
    (hz.isRightContinuous t).mono inter_subset_right
  have es (r : ℝ≥0) (hx : r ∈ Icc 0 T) : M r =ᵐ[P] gapAt S Z l θ id r := by
    filter_upwards [hm r hx.2,he r hx.2,gap_mass ord] with z hz hy hg
    rw [← hz]
    change ((Y r z).mass : ℝ) = _
    rw [hy]
    exact hg r
  filter_upwards [right_versions (l:=0) (v:=T) bot_le rr (gap_right hs tr hc) es] with z hz r ht
  exact hz r ⟨bot_le,ht⟩

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem masked_exit (δ : Ω → FiniteMeasure ℝ) (hd : Measurable[F l] δ) (hs : MeasurableSet[F l] S)
    (ha : 0 ≤ A₀)
    (sel : ∀ᵐ w ∂P.restrict S, Z l (θ w) = Z l w + δ w ∧ total (δ w) ≤ A₀) :
    Measurable[F l] (S.indicator δ) ∧
      (∀ᵐ w ∂P, (((S.indicator δ) w).mass : ℝ) ≤ A₀) ∧
      (∀ᵐ w ∂P.restrict S, Z l (θ w) = Z l w + S.indicator δ w) := by
  refine ⟨hd.indicator hs,?_,?_⟩
  · filter_upwards [(ae_restrict_iff' (F.le l S hs)).mp sel] with w hw
    by_cases h : w ∈ S
    · rw [indicator_of_mem h]
      exact (hw h).2
    · rw [indicator_of_notMem h]
      simpa using ha
  · filter_upwards [sel,ae_restrict_mem (F.le l S hs)] with w hw hk
    rw [indicator_of_mem hk]
    exact hw.1

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem reading_actual (V : Versions P F p) (z : Stopped P F p H a A₀) :
    (version_trial V z).KilledAt PathR ∧
    DS5.Cut.StartReading (version_trial V z) p.δ coord Wiener j ∧
    Right P p.t 2 (version_trial V z).mass ∧
    (∀ i ∈ Finset.Icc 1 j, ∀ r ∈ stage j i ((2-p.t : ℝ≥0) : ℝ),
      (version_trial V z).J (r+p.t) = {y | |y-p.x| < K * (Unified.Theory07.Killing.s i)^(1/q)}) := by
  refine ⟨version_killed V z,?_,version_right V z,window_dyadic p.t p.x K q j⟩
  exact initial_restricted (p:=version_trial V z) (ν:=p.ν) p.small p.hk
    (fun _ _ => rfl) (ae_of_all _ p.entry) (V.test_eq 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩)

end DS5.RealRows.Same43
