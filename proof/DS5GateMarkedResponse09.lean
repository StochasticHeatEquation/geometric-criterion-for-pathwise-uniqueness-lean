import DS5GateMarkedSigned09
import DS5GateActualResponse09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open SHEUnified.Group19
open SHEUnified.Group11.Source (marked)
theorem marked_response (a : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1)
    (h : JumpDiff D a γ ε g X u θ)
    (ho : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (X t (θ z)).toMeasure) :
    let Y := fun t z => X t (θ z)
    let v := fun t z => u t (θ z)
    let b := markGap a.A a.ξ γ u θ
    let R := inc X Y
    let edit := Mass.marked D ε a.ξ γ u
    ∃ (ms : Measurable edit) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space),
      let S := boxed edit ms
      Response P F i.val γ S R (gapDensity v u) b J M ∧
      Compensated D (markedSlice (fun z s y => b s z y) 0 1 univ) J ∧
      Tail.Jump Conv.basis D (Pair.heat 1 b) 0 1 univ M ∧
      (∀ {t : ℝ≥0}, t ≤ 1 → ∀ {φ : ℝ → ℝ}, IsTest φ →
        ∃ I, Compensated D (marked b 1 (block 0 t φ)) I ∧
          ∀ᵐ z ∂P, IntegrableOn (drift R φ z) (Ioc (0:ℝ) (t:ℝ)) volume ∧
            pair (R t z) φ = 1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), drift R φ z s)
              + (I 1 z + ∫ q, block 0 t φ q ∂S z)) ∧
      (∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + R t z) := by
  intro Y v b R edit
  obtain ⟨J,j,eq⟩ := h.mass
  obtain ⟨M,k,mild⟩ := h.heat
  obtain ⟨ad,cad,zero,sp⟩ := inc_jump h.l h.r ho
  have left := inc_jump_left h.l h.r ho
  have ord := Measure.ae_ae_of_ae_prod (left.mono fun _ hh => hh.2)
  have ms : Measurable edit := Mass.marked_meas D ε a.ξ γ h.l.predictable
  refine ⟨ms,J,M,?_,j,k,fun {_} ht {_} hφ => marked_equation h.weak cad sp ht hφ,sp⟩
  refine ⟨ad,cad,zero,gap_predictable h.r.predictable h.l.predictable,left.mono fun _ h => h.1,
     ?_,h.p,h.hf,?_,?_⟩
  · filter_upwards [ord] with z hz
    filter_upwards [hz] with s hs
    exact hs.mono fun y e => markGap_bound a hn hl e
  · intro t ht
    filter_upwards [eq,sp] with z hz he
    have e := hz t ht
    rw [he t ht] at e
    refine Eq.trans ?_ e
    simp [R,Y,pair,measureReal_def,← FiniteMeasure.ennreal_mass, ENNReal.toReal_add]
  filter_upwards [mild,ord] with z hz e
  rw [Local17.Short.strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [Clock.spaceTime,NNReal.coe_one] at hz
  have hi : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (volume:Measure ℝ),
      u t.1.toNNReal z t.2 ≤ v t.1.toNNReal z t.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (slice_meas (F:=F) (H:=u) h.l.predictable z) (slice_meas (F:=F) (H:=v) h.r.predictable z))).mpr e
  filter_upwards [hz,hi] with t ht hl
  rw [gapDensity,NNReal.coe_sub hl]
  exact ht

#print axioms marked_response
end DS5.Gate09
