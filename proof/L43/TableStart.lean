import L43.TableSection

/-! At absolute time zero include the whole batch. At a subsequent cut
the shifted table has no zero-time entry, including for an empty stage. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

local notation "Time" => WithTop ℝ≥0

def InGraph (P : Measure Ω) (T : ℝ≥0) (I : Inserts F n) (G : Set (ℝ≥0 × ℝ)) : Prop :=
  ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : Time) →
    ∀ᵐ x ∂(I.mass i ω).toMeasure, ((I.time i ω).untopA,x) ∈ G

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem opening_known (hx : Measurable[F 0] ξ) (I : Inserts F n) :
    Measurable[F 0] (openingMass ξ I) := by
  have h := impulse_at_known I (isStoppingTime_const F 0)
  rw [IsStoppingTime.measurableSpace_const] at h
  have he : Measurable[F 0] (fun ω => (openingMass ξ I ω).toMeasure) := by
    simp only [openingMass,FiniteMeasure.toMeasure_add]
    exact (measurable_subtypeVal.comp hx).add (measurable_subtypeVal.comp h)
  exact he.subtype_mk

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem opening_supported (h : InGraph P T I G)
    (hξ : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(openingMass ξ I ω).toMeasure, ((0 : ℝ≥0),x) ∈ G := by
  filter_upwards [h,hξ] with ω hw h0
  rw [openingMass,FiniteMeasure.toMeasure_add,ae_add_measure_iff]
  refine ⟨h0,?_⟩
  rw [impulseAt,FiniteMeasure.toMeasure_sum,ae_finsetSum_measure_iff]
  intro i _
  by_cases hi : ((0 : ℝ≥0) : Time) = I.time i ω
  · rw [ite_eq_left hi]
    have he := hw i (hi.ge.trans (WithTop.coe_le_coe.mpr bot_le))
    rwa [← hi,untop] at he
  rw [ite_eq_right hi]
  simp

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem inside_stage (h : InGraph P T I G) (hle : z.last ≤ T) (hf : Fits G z) :
    ∀ᵐ ω ∂P, ∀ i, (z.cut : Time) < I.time i ω → I.time i ω ≤ (z.last : Time) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval z.domain).V := by
  filter_upwards [h] with ω hw i hi he
  have h₀ := coe_of_le he
  have ht : (I.time i ω).untopA ∈ Ioc z.cut z.last :=
    ⟨WithTop.coe_lt_coe.mp (hi.trans_eq h₀.symm),WithTop.coe_le_coe.mp (h₀.le.trans he)⟩
  exact (hw i (he.trans (WithTop.coe_le_coe.mpr hle))).mono fun x hx => (hf.inside _ ht x).mp hx

theorem free_opening (g : StableEvolution D none T c v ξ (.inserted .empty I) Y) :
    Y 0 =ᵐ[P] openingMass ξ I :=
  opening_state_eq D g (opening_mass_read none I
    (ae_of_all _ fun _ => ae_of_all _ fun _ => trivial)
    (ae_of_all _ fun _ _ _ => ae_of_all _ fun _ => trivial))

theorem local_opening (hl : z.last ≤ T) (hf : Fits G z) (h : InGraph P T I G)
    (hx : onWindow P ξ z.domain)
    {Z : ℝ≥0 → Law Ω} (g : StableEvolution (Shift.prm D z.cut) (some z.domain)
      z.length (rel z.cut c) u ξ (.inserted .empty (FiniteTable.window z.cut z.length I)) Z) :
    Z 0 =ᵐ[P] ξ := by
  have e := opening_state_eq _ g (opening_mass_read (some z.domain) _ hx
    (supported (inside_stage h hl hf)))
  filter_upwards [e] with ω hw
  rw [hw,openingMass,batch,ite_eq_right (fun hi => lt_irrefl _ hi.1),add_zero]

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.opening_supported
#print axioms Unified.Theory11.Restart43.local_opening
