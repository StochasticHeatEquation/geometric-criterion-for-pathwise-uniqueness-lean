import STV8SiteLocal

/-! The unrestricted gap is evaluated directly on the two physical paths.
Its martingale follows from the original mass martingale, including the
initial observation and the terminal observation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem identity (hs : MeasurableSet[F t] S) : Chart P F t S S id id :=
  ⟨hs,hs,measurable_id,measurable_id,fun _ => measurable_id,fun _ => measurable_id,
    ae_of_all _ (fun _ => rfl),ae_of_all _ (fun _ => rfl),Measure.map_id⟩

def amount (X : Paths.Process Ω) := fun r w => total (X r w)
def full (S : Set Ω) (θ : Ω → Ω) (X : Paths.Process Ω) :=
  pullMass S θ (amount X) - pullMass S id (amount X)

variable {X : Paths.Process Ω}
omit m in
theorem full_gap (S : Set Ω) (θ : Ω → Ω) (X : Paths.Process Ω) (t : ℝ≥0) (w : Ω)
    (v : ℝ≥0) :
    full S θ X (v+t) w = gapAt S X t θ id v w := by
  by_cases hw : w ∈ S <;>
    simp [full,pullMass,amount,gapAt,afterCut,hw,add_comm v t]

theorem full_mart (c : Chart P F t S D θ η)
    (h : Martingale (fun u : Icc t (2:ℝ≥0) => amount X u.val) (interval F t 2) P) :
    Martingale (fun u : Icc t (2:ℝ≥0) => full S θ X u.val) (interval F t 2) P :=
  (c.symm.mart (Z:=amount X) h).sub ((identity c.src).mart (Z:=amount X) h)

omit [IsProbabilityMeasure P] in
theorem full_bound {δ : Ω → State} {U : ℝ} (hs : MeasurableSet[F t] S) (hu : 0 ≤ U)
    (sel : ∀ᵐ w ∂P.restrict S, X t (θ w) = X t w + δ w ∧ total (δ w) ≤ U) :
    ∀ᵐ w ∂P, full S θ X t w ≤ U := by
  filter_upwards [(ae_restrict_iff' (F.le _ _ hs)).mp sel] with w hw
  by_cases h : w ∈ S
  · obtain ⟨e,u⟩ := hw h
    simpa [full,pullMass,amount,h,e,total_add] using u
  · simpa [full,pullMass,h] using hu

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.full_gap
#print axioms DS5.RealRows.Sign.full_mart

