import Unified.Local18.FiniteSites
import Unified.Local17.FocusedMany
import Unified.Local17.Pin19ManyPairBind

/-! The last conditional step of v8 zoom-boundary-hits-proof, 46–76.
Only the marginal at physical time one is used. The neighbourhood and
the failure bounds can depend on the pair configuration and on L. -/
open MeasureTheory ProbabilityTheory Set Unified.Shift
open Unified.Local17.Physical (Law unitMany lateBoundary lateBoundary_eq many_unit_borel)
open scoped NNReal ENNReal ENat
noncomputable section
namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def zeroAtSite (x : ℝ) : Set FM := {ξ | readProfile ξ x = 0}

def openGapOccupied (a b : ℝ) : Set FM :=
  {ξ | 0 < ξ.toMeasure (Ioo a b)}

theorem zeroAtSite_meas (x : ℝ) : MeasurableSet (zeroAtSite x) := by
  have h : Measurable (fun ξ : FM => readProfile ξ x) :=
    (ContinuousMap.measurable_eval x).comp measurable_recover
  exact measurableSet_eq_fun h measurable_const

theorem openGapOccupied_meas (a b : ℝ) : MeasurableSet (openGapOccupied a b) :=
  measurableSet_lt measurable_const
    ((Measure.measurable_coe measurableSet_Ioo).comp measurable_subtypeVal)

variable {m : ℕ} {x a b : Fin m → ℝ} {ρ : ℝ}

theorem PairSites.unitMany_of_good (sites : PairSites x a b ρ) (ξ : FM)
    (reg : ξ ∈ regularMeasures) (good : ∀ i, ξ ∉ zeroAtSite (x i))
    (empty : ∀ i, ξ ∉ openGapOccupied (a i) (b i)) :
    ξ ∈ unitMany m := by
  have pos (i) : 0 < readProfile ξ (x i) := lt_of_le_of_ne zero_le (Ne.symm (good i))
  have gap (i) : ξ.toMeasure (Ioo (a i) (b i)) = 0 :=
    le_antisymm (not_lt.mp (empty i)) zero_le
  change (m : ℕ∞) ≤ (lateBoundary ξ ∩ Ioo (-1) 1).encard
  rw [lateBoundary_eq (recoveredProfile ξ).continuous (recover_spec reg)]
  exact sites.boundary reg pos gap

/-- Set up actual zero and positive-mass events and return the physical
kernel bound. Membership already witnesses nonemptiness for the pointwise
conclusion. Only the separate infimum needs an explicit witness. -/
theorem many_pair_real_event (sites : PairSites x a b ρ) (L : ℝ)
    {K : Law} {P Q : Kernel FM FM} [IsMarkovKernel Q]
    {O : Set FM} (mo : MeasurableSet O) {u v : FM → Fin m → ℝ}
    (prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ))
    (step : ∀ μ ∈ box L, K 1 μ = (P μ).bind Q)
    {p : ℝ} (hp : 0 < p) (access : ∀ μ ∈ box L, p ≤ (P μ).real O)
    (hs : ∀ η ∈ O, ∀ i, (Q η).real (zeroAtSite (x i)) ≤ u η i)
    (ho : ∀ η ∈ O, ∀ i, (Q η).real (openGapOccupied (a i) (b i)) ≤ v η i)
    (budget : ∀ η ∈ O, ∑ i, (u η i + v η i) ≤ 1/2)
    (full : ∀ η ∈ O, ∀ᵐ ξ ∂Q η, ξ ∈ regularMeasures) :
    0 < p/2 ∧ (∀ μ ∈ box L, p/2 ≤ (K 1 μ).real (unitMany m)) ∧
      ((box L).Nonempty → p/2 ≤ sInf ((fun μ => (K 1 μ).real (unitMany m)) '' box L)) := by
  have applyBind (hne : (box L).Nonempty) :=
    Unified.Local19.many_pair_bind m L (box:=box) hne (K:=K) (P:=P) (Q:=Q)
      (E:=unitMany m) (regular:=regularMeasures) mo (many_unit_borel m)
      (badSite:=fun i => zeroAtSite (x i))
      (occupied:=fun i => openGapOccupied (a i) (b i))
      (a:=u) (b:=v) prob step hp access hs ho budget full sites.unitMany_of_good
  exact ⟨half_pos hp,fun μ hμ => (applyBind ⟨μ,hμ⟩).2.1 μ hμ,
    fun hne => (applyBind hne).2.2⟩

/-- Empty family check. The error budget is now vacuous, while the
continuation and neighbourhood inputs are the same as for positive m. -/
example (L : ℝ) {K : Law} {P Q : Kernel FM FM} [IsMarkovKernel Q]
    {O : Set FM} (mo : MeasurableSet O)
    (prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ))
    (step : ∀ μ ∈ box L, K 1 μ = (P μ).bind Q)
    {p : ℝ} (hp : 0 < p) (access : ∀ μ ∈ box L, p ≤ (P μ).real O)
    (full : ∀ η ∈ O, ∀ᵐ ξ ∂Q η, ξ ∈ regularMeasures) :
    0 < p/2 ∧ (∀ μ ∈ box L, p/2 ≤ (K 1 μ).real (unitMany 0)) ∧
      ((box L).Nonempty → p/2 ≤ sInf ((fun μ => (K 1 μ).real (unitMany 0)) '' box L)) := by
  obtain ⟨x,a,b,ρ,sites⟩ := finite_pair_sites 0
  exact many_pair_real_event sites L (K:=K) (P:=P) (Q:=Q) mo
    (u:=fun _ _ => 0) (v:=fun _ _ => 0) prob step hp access
    (fun _ _ i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
    (fun _ _ => by simp) full

end Unified.Local18

#check Unified.Local18.zeroAtSite
#print axioms Unified.Local18.zeroAtSite
#check Unified.Local18.openGapOccupied
#print axioms Unified.Local18.openGapOccupied
#check Unified.Local18.zeroAtSite_meas
#print axioms Unified.Local18.zeroAtSite_meas
#check Unified.Local18.openGapOccupied_meas
#print axioms Unified.Local18.openGapOccupied_meas
#check Unified.Local18.PairSites.unitMany_of_good
#print axioms Unified.Local18.PairSites.unitMany_of_good
#check Unified.Local18.many_pair_real_event
#print axioms Unified.Local18.many_pair_real_event
#check Unified.Local18.finite_pair_sites
#print axioms Unified.Local18.finite_pair_sites
#check Unified.Local18.PairSites.boundary
#print axioms Unified.Local18.PairSites.boundary
#check Unified.Local18.finite_pair_boundary
#print axioms Unified.Local18.finite_pair_boundary
#check Unified.Local17.Physical.unitMany
#print axioms Unified.Local17.Physical.unitMany
#check Unified.Local17.Physical.many_unit_borel
#print axioms Unified.Local17.Physical.many_unit_borel
#check Unified.Local17.Physical.lateBoundary_eq
#print axioms Unified.Local17.Physical.lateBoundary_eq
#check Unified.Local19.many_pair_bind
#print axioms Unified.Local19.many_pair_bind
#check Unified.Shift.recover_spec
#print axioms Unified.Shift.recover_spec
