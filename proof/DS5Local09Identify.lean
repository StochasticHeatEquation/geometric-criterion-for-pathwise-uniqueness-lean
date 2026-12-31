import DS5Local09Edit
import R9MarkGrid

/-! The cut of the L08 success event on the L17 canonical physical space.
We intersect with the actual active set to obtain a literal inclusion,
and prove that this does not change its conditional probability. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open Unified.Local16 Unified.Local17 Unified.Stable Group17.StableArray
open G23.JointLaw (MarkedData MarkedLaw)
open DS5.Config (Sample probLaw driver)
open Unified.Local17.Zoom.Jump (markUnit)
open scoped NNReal ENNReal ProbabilityTheory
namespace DotCM.Fields.L09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
universe w
variable {α : Stable.Index} {γ : ℝ} {b : Strong.Fixed α.val}
    {ρ : Measure MarkedData} {K : Strong.Laws MarkedData} [IsMarkovKernel K]
    {r : Strong.Reader MarkedData} {μ : Strong.State}
    {s h : ℝ≥0} {x c ε : ℝ} {hh : 0 < h} {hc : 1 < c}

open SHEClosed.Actual.Tight.Series (MarkedPath)
variable {L : Set MarkedData} {T : MarkedData → MarkedData}
    {weight : MarkedData → ℝ} {V : Sample α → ℝ} {k U δ A B p : ℝ}
    {X : Paths.Process (Sample α)} {u : Paths.Field (Sample α)}

def RealCut (X : Paths.Process (Sample α)) (μ : Strong.State)
    (r : Strong.Reader MarkedData) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (he : 0 < ε)
    (V : Sample α → ℝ) (E : Set MarkedData) (T : MarkedData → MarkedData) (p : ℝ) : Prop :=
  let Z := fullArray (driver α) .all
  let op := DS5.Push.upper α (s+h) x ε h he (NNReal.coe_pos.mpr hh)
  ∃ S : Set (Sample α), MeasurableSet[DS5.Config.F α (s+h)] S ∧
    S ⊆ op.active ∧ S ⊆ Z ⁻¹' E ∧
    (S.indicator (fun _ => (1:ℝ)) =ᵐ[probLaw α] Gate.ticket (driver α) E) ∧
    (∀ᵐ z ∂probLaw α, 0 < V z →
      p ≤ condExp (DS5.Config.F α s) (probLaw α) (S.indicator (fun _ => (1:ℝ))) z) ∧
    (∀ᵐ z ∂(probLaw α).restrict S, Z (op.transform z) = T (Z z) ∧
      ∀ t, (r (μ,Z z)).val t = X t z ∧ (r (μ,T (Z z))).val t = X t (op.transform z))

theorem identify_success (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (sol : MarkedPath (driver α) b.scheme γ μ X u)
    (he : 0 < ε) {hc : 1 < 1+ε}
    (pr : Gate.Prepared (driver α) ρ r μ weight s hh x hc L T)
    (eq : V =ᵐ[probLaw α] weight ∘ fullArray (driver α) .all)
    (ok : Gate.Success (driver α) ρ weight (Gate.atState r μ (s+h)) s h L T k x U δ A B p) :
    RealCut X μ r s hh x he V
      (Gate.win weight (Gate.atState r μ (s+h)) L T h k x U δ A B) T p := by
  let op := DS5.Push.upper α (s+h) x ε h he (NNReal.coe_pos.mpr hh)
  let E := Gate.win weight (Gate.atState r μ (s+h)) L T h k x U δ A B
  let Z := fullArray (driver α) .all
  let S := (Z ⁻¹' E) ∩ op.active
  have act : MeasurableSet[DS5.Config.F α (s+h)] op.active := by
    apply op.active_meas
    intro y hy
    have y0 : y ∈ (DS5.Push.cell α (s+h) x ε h (NNReal.coe_pos.mpr hh)).carrier := hy
    rw [cell_eq α s hh x he hc] at y0
    exact y0.1.2.trans (add_le_add le_rfl (half_le_self hh.le))
  have mS : MeasurableSet[DS5.Config.F α (s+h)] S :=
    (Gate.mark_known (driver α) (s+h) ok.known).inter act
  have common := same_edit_low α s hh x he hc
  have ind : S.indicator (fun _ => (1:ℝ)) =ᵐ[probLaw α] Gate.ticket (driver α) E := by
    filter_upwards [pr.low_exact,common] with z lo ed
    change S.indicator (fun _ => (1:ℝ)) z = (Z ⁻¹' E).indicator (fun _ => (1:ℝ)) z
    by_cases hz : z ∈ Z ⁻¹' E
    · have hs : z ∈ S := ⟨hz,(ed (lo.mp (ok.single hz))).1⟩
      rw [indicator_of_mem hs,indicator_of_mem hz]
    rw [indicator_of_notMem (show z ∉ S from fun h => hz h.1),indicator_of_notMem hz]
  refine ⟨S,mS,inter_subset_right,inter_subset_left,ind,?_,?_⟩
  · filter_upwards [eq,ok.prob,condExp_congr_ae (m:=DS5.Config.F α s) ind] with z ew lower ce hv
    rw [ce]
    exact lower (by rw [ew] at hv; exact hv)
  have actual := (Strong.marked_original_map (b:=b) sol hr).2
  have edited := picked_ae (driver α) s hh x hc actual
  apply (ae_restrict_iff' ((DS5.Config.F α).le _ _ mS)).mpr
  filter_upwards [pr.low_exact,common,picked_record (driver α) (b:=b) ha hr pr,
    actual,edited] with z lo same record original moved hz
  have hzL : Z z ∈ L := ok.single hz.1
  have hzlow := lo.mp hzL
  have e : picked (driver α) s hh x hc z = op.transform z :=
    (picked_in (driver α) s hh x hc hzlow).trans (same hzlow).2.symm
  have recEq : Z (op.transform z) = T (Z z) := by
    rw [← e]
    exact record.trans (show Gate.oneWay L T (Z z) = T (Z z) from ite_eq_left hzL)
  refine ⟨recEq,fun t => ⟨original t,?_⟩⟩
  rw [← recEq,← e]
  exact moved t

#print axioms identify_success
end DotCM.Fields.L09
