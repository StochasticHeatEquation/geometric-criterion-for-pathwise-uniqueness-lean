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

theorem gap_charge (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (same : ∀ z, (Shift.prm D l).N (θ z) = (Shift.prm D l).N z)
    (δ : Ω → FiniteMeasure ℝ)
    (eq : ∀ᵐ z ∂P.restrict S, Z l (θ z) = Z l z + δ z) :
    ∃ I, stable45 (Shift.prm D l) (coef45 (multiplier reg γ S θ l U₀) (change S θ l U₀)) I ∧
      ∀ᵐ z ∂P, ∀ r, gapAt S Z l θ id r z =
        (((S.indicator δ) z).mass : ℝ) + (I r z - I 0 z) := by
  have rh : Local16.ClockRoot.MarkedEquation D reg.scheme γ μ Z U₀ := ⟨sol.data,sol.equation⟩
  obtain ⟨I,hi,_,_,hm⟩ := RegularizedBounds.jump_identity sol.data (Stable.root_input rh)
  let J := fun t z => I (l+t) z - I l z
  let B := fun r z y => (amplitude reg.scheme γ U₀ (l+r) z y : ℝ)
  have hJ : stable45 (Shift.prm D l) B J := by
    have h := Shift.compensated_shift (τ:=fun _ => l) (E:=Shift.prm D l)
      (isStoppingTime_const F l) hi (fun _ => rfl)
    unfold stable45
    convert h using 1
    funext p
    simp [Shift.shifted,Shift.translate,timeMarkField,Local16.driver,B]
  have live : MeasurableSet[after F l 0] S := by rw [after,Shift.const,add_zero]; exact hs
  have ca : ∀ r, Measurable[after F l r,after F l r] θ := by
    intro r; rw [after,Shift.const]; exact causal _
  have h1 := relay_physical live tr ca same hJ
  have h2 := relay_physical live (SHEUnified.Group19.Killed.transport_id P S) (fun _ => measurable_id) (fun _ => rfl) hJ
  have hn := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans sol.range.1
  have eqB : coef45 (multiplier reg γ S θ l U₀) (change S θ l U₀) =
      relayField S θ B - relayField S id B := by
    funext r z y
    change ratio25 reg γ (post S id l U₀) (post S θ l U₀) r z y *
      Gate09.diff (post S id l U₀) (post S θ l U₀) r z y = _
    rw [ratio25_mul reg hn sol.range.2.le]
    by_cases e : z ∈ S <;> simp [Gate09.diff,post_amp,post,e,relayField,B]
  refine ⟨relay S θ J - relay S id J,?_,?_⟩
  · rw [eqB]
    unfold stable45 at *
    have h := h1.sub h2
    convert h using 1
    funext p
    simp only [Local16.driver,Pi.sub_apply,sub_mul]
  · have mS := F.le l _ hs
    filter_upwards [hm,(ae_restrict_iff' mS).mp (transport_event tr hm),
      (ae_restrict_iff' mS).mp eq] with z hz hw hi r
    by_cases e : z ∈ S
    · have h₀ := congrArg SHEUnified.PairFive.Restart.total (hi e)
      rw [total_add] at h₀
      simp only [gapAt,SHEUnified.PairFive.Restart.afterCut,relay,Pi.sub_apply,
        indicator_of_mem e,id_eq,J,add_zero]
      simp_rw [← DS5.Cut.total_mass] at h₀ ⊢
      linarith only [hz (l+r),hz l,hw e (l+r),hw e l,h₀]
    simp [gapAt,SHEUnified.PairFive.Restart.afterCut,relay,e]

end DS5.RealRows.Same43