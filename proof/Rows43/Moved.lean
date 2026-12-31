import Rows43.Coordinates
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

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem cut_shift (hs : MeasurableSet[F l] S) :
    MeasurableSet[after F l 0] S := by rw [after,Shift.const,add_zero]; exact hs

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem causal_shift (l : ℝ≥0) (causal : ∀ r, Measurable[F r,F r] θ) :
    ∀ r, Measurable[after F l r,after F l r] θ := by
  intro r; rw [after,Shift.const]; exact causal _

theorem post_jump (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (same : ∀ z, (Shift.prm D l).N (θ z) = (Shift.prm D l).N z) (T : ℝ≥0) :
    ∃ M, Tail.Jump Conv.basis (Shift.prm D l)
      (Conv.integrand T 1 (amplitude reg.scheme γ (post S θ l U₀))) 0 T univ M ∧
      ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime T,
        (post S θ l U₀ p.1.toNNReal z p.2 : ℝ) =
        HeatStart.evolve (exitAt S Z l θ z) p.1 p.2 + M T z p := by
  have h := moved_readable (b:=reg) (γ:=γ) (X:=Z) (μ:=μ) (u:=U₀) (d:=.marked D) sol l
  have hn := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans sol.range.1
  have a := Local16.Strong.jump_window h hn sol.range.2.le (marked_probes (b:=reg) sol l)
  obtain ⟨M,j,hr⟩ := a.mild T
  let E := Shift.randomPRM D (τ:=fun _ => l) (at_stop F l)
  change Tail.Jump Conv.basis E (Conv.integrand T 1
    (amplitude reg.scheme γ (fun t => U₀ (l+t)))) 0 T univ M at j
  have moved := move_jump (cut_shift hs) tr (causal_shift l causal) same (E:=E) (fun _ => rfl) j
  refine ⟨moveSpace S θ M,?_,?_⟩
  · rw [post_amp]
    convert moved using 1
    funext t z y
    by_cases hz : z ∈ S <;> simp [Conv.integrand,post,hz,amplitude]
  · filter_upwards [(ae_restrict_iff' (F.le _ _ hs)).mp (transport_event tr hr)] with z hz
    by_cases e : z ∈ S
    · filter_upwards [(hz e).2.2] with p hp
      simpa only [post,e,ite_true,exitAt,indicator_of_mem e,moveSpace] using hp
    · have dom : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
        rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
      have zero : ((0:Conv.Space) : ℝ × ℝ → ℝ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
      filter_upwards [ae_mono dom zero] with p hp
      simp [post,e,exitAt,moveSpace,HeatStart.evolve]

end DS5.RealRows.Same43