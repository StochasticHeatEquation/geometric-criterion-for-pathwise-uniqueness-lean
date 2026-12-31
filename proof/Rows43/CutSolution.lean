import Rows43.Moved
import Rows43.Difference
import Rows43.Link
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

theorem cut_horizon (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (same : ∀ z, (Shift.prm D l).N (θ z) = (Shift.prm D l).N z)
    (δ : Ω → FiniteMeasure ℝ)
    (eq : ∀ᵐ z ∂P.restrict S, Z l (θ z) = Z l z + δ z) (T : ℝ≥0) :
    HorizonFull (Shift.prm D l) (stableHeat none) T univ
      (multiplier reg γ S θ l U₀) (change S θ l U₀)
      (givenField (T:=T) (F:=after F l) none (S.indicator δ) .empty) := by
  have hn := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans sol.range.1
  have h₀ := post_predictable (θ:=id) hs (fun _ => measurable_id) sol.data.predictable
  have h₁ := post_predictable hs causal sol.data.predictable
  obtain ⟨M,hi,hm⟩ := post_jump sol hs (SHEUnified.Group19.Killed.transport_id P S)
    (fun _ => measurable_id) (fun _ => rfl) T
  obtain ⟨N,hj,hn'⟩ := post_jump sol hs tr causal same T
  apply gap_horizon hn sol.range.2.le h₀ h₁ hi hj hm
  filter_upwards [hn',(ae_restrict_iff' (F.le _ _ hs)).mp eq] with z hz h
  have ee : exitAt S Z l θ z = exitAt S Z l id z + S.indicator δ z := by
    by_cases m : z ∈ S
    · simpa only [exitAt,indicator_of_mem m,id_eq] using h m
    simp [exitAt,m]
  rwa [ee] at hz

theorem physical_free (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (same : ∀ z, (Shift.prm D l).N (θ z) = (Shift.prm D l).N z)
    (δ : Ω → FiniteMeasure ℝ)
    (eq : ∀ᵐ z ∂P.restrict S, Z l (θ z) = Z l z + δ z)
    (h : StableEvolution (Shift.prm D l) none T (multiplier reg γ S θ l U₀) u
      (S.indicator δ) .empty Y) :
    Root45 P α.val T (multiplier reg γ S θ l U₀) u ∧
      (∀ r ≤ T, gapAt S Z l θ id r =ᵐ[P] mass Y r) ∧
      (∀ᵐ z ∂P, ∀ᵐ p ∂box T univ, u p.1 z p.2 = change S θ l U₀ p.1 z p.2) := by
  have hm := cut_horizon sol hs tr causal same δ eq T
  have ueq := (h.2.2.2.2.2 T le_rfl _ hm).1
  have root := ratio_root sol hs tr (h.2.2.1.mono fun _ g => g.mono fun _ hx => hx.1) ueq
  obtain ⟨I,hi,pay⟩ := gap_charge sol hs tr causal same δ eq
  have hn := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans sol.range.1
  have h₀ := post_predictable (θ:=id) hs (fun _ => measurable_id) sol.data.predictable
  have h₁ := post_predictable hs causal sol.data.predictable
  have pc := (ratio25_multiplier (i:=α) reg hn sol.range.2.le h₀ h₁).1
  exact ⟨root,charge_link h hi pay pc hm.1 ueq,ueq⟩

end DS5.RealRows.Same43