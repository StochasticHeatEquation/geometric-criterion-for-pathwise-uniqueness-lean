import L43L17.PullIntegral
import L43L17.SamePRM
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

open FarPair

omit m in
theorem relay_restore (l : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ) :
    restore l (relayField S θ u) = relayField S θ (restore l u) := by
  funext r z y
  rcases le_or_gt r l with h|h
  · rw [restore_cut _ _ h]
    simp [relayField,restore_cut _ _ h]
  · rw [restore_active _ h]
    simp [relayField,restore_active _ h]

omit m in
theorem relay_zero (hu : u 0 = 0) : relayField S θ u 0 = 0 := by
  funext z x
  simp [relayField,hu]

/-- A transported reading uses the original shifted counting measure.
The label may be the inverse image row. No second killed solution is introduced. -/
def InverseDriver (D : MarkedPRM α P F) (p : Origin Ω K q j)
    (V : Versions P F p) : Prop :=
  ∀ (B : Set Ω) (η : Ω → Ω), MeasurableSet[F p.t] B → Transport P B η →
    (∀ r, Measurable[F r,F r] η) →
    (∀ z, (Shift.prm D p.t).N (η z) = (Shift.prm D p.t).N z) →
    ∀ {H a C c h : ℝ} (e : Label P F q H a K C c h),
      e.t = p.t → e.J = p.ball → (∀ v, e.X v = relay B η (V.pairing v)) → OnStable e D

theorem inverse_driver
    (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (V : Versions P F (roll p X)) (D : MarkedPRM α P F)
    (hm : Signed43.MassLaw P (after F p.t) (stable45 (Shift.prm D p.t))
      (sealed p) steps (2-p.t) d u (initial p) X) :
    InverseDriver D (roll p X) V := by
  intro S θ hs tr causal same H' a' C' c' h' e et ej eq
  change MeasurableSet[F p.t] S at hs
  change e.t = p.t at et
  change e.J = p.ball at ej
  have ms : MeasurableSet[after F p.t 0] S := by
    rw [after,Shift.const,add_zero]; exact hs
  have ca (r : ℝ≥0) : Measurable[after F p.t r, after F p.t r] θ := by
    rw [after,Shift.const]; exact causal _
  apply stable
  rw [et,ej]
  intro v hv
  obtain ⟨A,_,_,_,_,therm⟩ := hm
  obtain ⟨J,hJ,_⟩ := (therm (v-p.t) (tsub_le_tsub_right hv.2 p.t)).2
  let G := integrand45 (v-p.t) d u (A.weight (v-p.t))
  have hi := relay_physical (D:=Shift.prm D p.t) ms tr ca same hJ.physical
  obtain ⟨hp,J',hj,he⟩ := physical_mark D (relay_zero reading_zero) hi
  refine ⟨baseMark (restore p.t (relayField S θ G)),J',hp,?_,?_,mark_finite hj v,hj,?_⟩
  · intro z t y ht
    rw [baseMark,relay_restore]
    by_cases k : z ∈ S <;> simp [relayField,G,k,restore_time _ _ ht]
  · apply ae_of_all
    intro x ht hy
    rw [baseMark,relay_restore]
    by_cases k : x.1 ∈ S <;> simp [relayField,G,k,restore_space hJ _ _ ht hy]
  have hv' := same_read g hJ hv (V.test_eq v hv) (V.test_right v hv)
  have te := (ae_restrict_iff' (F.le _ S hs)).mp (transport_event tr hv')
  filter_upwards [te,he] with z hz hx r hr
  rw [eq v]
  have step (s : ℝ≥0) (hs' : s ∈ Icc p.t v) : relay S θ (V.pairing v) s z =
      S.indicator (fun w => startRead (initial p) (A.weight (v-p.t)) (θ w)) z +
        (J' s z - J' p.t z) := by
    have e := hx (s-p.t)
    rw [add_tsub_cancel_of_le hs'.1] at e
    rw [← e]
    by_cases h : z ∈ S
    · simp only [relay,indicator_of_mem h]
      exact hz h s hs'
    · simp only [relay,indicator_of_notMem h,add_zero]
  rw [step r hr,step p.t ⟨le_rfl,hv.1⟩,sub_self,add_zero]

end DS5.RealRows.Same43
