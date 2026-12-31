import DS5GateS25Limits09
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

open DS5.First
open scoped symmDiff
theorem first_present_known (D : MarkedPRM i P F) (W : Stable.Window i) :
    MeasurableSet[(stopping D W).measurableSpace] (present D W) := by
  have e : present D W = (fun z => whenFirst (D.N z) W.carrier) ⁻¹' {⊤}ᶜ := by
    ext z
    by_cases hz : D.N z W.carrier = 0 <;> simp [present,whenFirst,hz]
    exact WithTop.coe_ne_top
  rw [e]
  exact (stopping D W).measurable (measurableSet_singleton _).compl

theorem first_site_known (D : MarkedPRM i P F) (W : Stable.Window i) :
    Measurable[(stopping D W).measurableSpace] (site D W) := by
  intro B hb
  let V : Stable.Window i := ⟨W.carrier ∩ B,W.measurable.inter hb,
    ne_top_of_le_ne_top W.finite (measure_mono inter_subset_left)⟩
  let U := {ω | whenFirst (D.N ω) W.carrier = whenFirst (D.N ω) V.carrier}
  let A := (present D W ∩ U) ∪ ((present D W)ᶜ ∩ { _ω : Ω | ((0,0,0) : Point) ∈ B})
  have hu : MeasurableSet[(stopping D W).measurableSpace] U :=
    (stopping D W).measurableSet_eq_stopping_time (stopping D V)
  have ha : MeasurableSet[(stopping D W).measurableSpace] A :=
    ((first_present_known D W).inter hu).union
      ((first_present_known D W).compl.inter (measurable_const hb))
  have he : site D W ⁻¹' B =ᵐ[P] A := by
    filter_upwards [samples D W,samples D V] with ω hw hv
    by_cases hn : D.N ω W.carrier = 0
    · simp [site,A,present,hn,First.empty hn]
    · simpa only [A,present,site,U,mem_preimage,mem_ofPred_eq,mem_union,mem_inter_iff,
        mem_compl_iff,hn,ne_eq,not_false_eq_true,not_true_eq_false,true_and,false_and,
        or_false] using first_in_iff (B:=B) hw hv hn
  have null := Filtration.IsComplete.measurableSet_of_null
    (𝓕:=F) (measure_symmDiff_eq_zero_iff.mpr he.symm) 0
  have na : MeasurableSet[(stopping D W).measurableSpace] (A ∆ (site D W ⁻¹' B)) :=
    ((stopping D W).measurableSet _).mpr
      ⟨le_iSup (fun s => F s) 0 _ null,fun t => (F.mono bot_le _ null).inter (stopping D W t)⟩
  rw [← symmDiff_symmDiff_cancel_left A (site D W ⁻¹' B)]
  exact ha.symmDiff na

theorem first_clock_known (D : MarkedPRM i P F) (W : Stable.Window i) :
    Measurable[(stopping D W).measurableSpace,F.predictable] (fun z => (τ D W z,z)) := by
  have h := stopping D W
  have mτ : Measurable[h.measurableSpace] (τ D W) := (first_site_known D W).fst
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro B hb
    have mB : MeasurableSet[h.measurableSpace] B :=
      (h.measurableSet B).mpr ⟨le_iSup (fun s => F s) ⊥ _ hb,fun t => (F.mono bot_le _ hb).inter (h t)⟩
    exact (mτ (measurableSet_singleton ⊥)).inter mB
  intro s B hb
  have me := (h.measurableSet _).mp (mτ (measurableSet_Ioi (a:=s)))
  refine (h.measurableSet _).mpr ⟨me.1.inter (le_iSup (fun t => F t) s _ hb),fun t => ?_⟩
  rcases le_or_gt s t with hst|hst
  · change MeasurableSet[F t] (((τ D W ⁻¹' Ioi s) ∩ B) ∩
        {z | whenFirst (D.N z) W.carrier ≤ (t : WithTop ℝ≥0)})
    rw [inter_right_comm]
    exact (me.2 t).inter (F.mono hst _ hb)
  have e : ((fun z => (τ D W z,z)) ⁻¹' (Ioi s ×ˢ B)) ∩
      {z | whenFirst (D.N z) W.carrier ≤ (t : WithTop ℝ≥0)} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,hs⟩
    have hp : s < τ D W z := hz.1
    change whenFirst (D.N z) W.carrier ≤ (t : WithTop ℝ≥0) at hs
    unfold whenFirst at hs
    split_ifs at hs
    · exact (WithTop.coe_lt_top t).not_ge hs
    exact (not_lt.mpr ((WithTop.coe_le_coe.mp hs).trans hst.le)) hp
  rw [e]
  exact @MeasurableSet.empty _ (F t)

#print axioms first_present_known
#print axioms first_site_known
#print axioms first_clock_known
end DS5.Gate09
