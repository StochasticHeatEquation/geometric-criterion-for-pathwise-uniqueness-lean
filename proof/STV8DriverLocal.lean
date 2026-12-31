import STV8DriverSource
import Unified.TailStableProj

/-! Localization follows from the physical equation by taking the other
integral identically zero and its process identically one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}


theorem PhysicalTests.localOn [F.IsComplete P] [F.IsRightContinuous]
    {p : Origin Ω K q J} (src : PhysicalTests V p.t p.ball p.test)
    (obs : Measurable[F p.t] (fun w => (p.ν p.t w).toMeasure))
    (cap : Integrable (p.mass p.t) P) (v : ℝ≥0) (hv : v ∈ Icc p.t 2) :
    LocalOn P F p.t v (p.test v) := by
  obtain ⟨g,I,hi,_,_,eq⟩ := src v hv
  have hm := p.adapted (F:=F) hv (show p.t ∈ Icc p.t v from ⟨le_rfl,hv.1⟩) obs
  have hi₀ : Integrable (p.test v p.t) P :=
    cap.mono' ((hm.mono (F.le _) le_rfl).aestronglyMeasurable)
      (ae_of_all _ (fun w => by
        rw [Real.norm_of_nonneg (p.nonneg _ _ _)]
        exact p.bound _ _ _))
  have h := disjoint_stable_product (X:=p.test v) (Y:=1) hv.1 hi (Compensated.zero V)
    (ae_of_all _ (fun _ _ => mul_zero _)) hm measurable_const
    (ae_of_all _ (fun w r _ => ⟨p.nonneg r v w,zero_le_one⟩)) eq
    (ae_of_all _ (fun _ _ _ => by simp))
  have loc := h.2.1
  simp only [Pi.one_apply,mul_one] at loc
  exact loc hi₀

theorem PhysicalTests.of_dom [F.IsComplete P] [F.IsRightContinuous]
    {p : Origin Ω K q J} (src : PhysicalTests V p.t p.ball p.test)
    (obs : Measurable[F p.t] (fun w => (p.ν p.t w).toMeasure))
    {Z : Ω → ℝ} (hm : Integrable Z P) (dom : p.mass p.t ≤ᵐ[P] Z)
    (v : ℝ≥0) (hv : v ∈ Icc p.t 2) : LocalOn P F p.t v (p.test v) := by
  apply src.localOn obs _ v hv
  have me : Measurable (p.mass p.t) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (obs.mono (F.le _) le_rfl)).ennreal_toReal
  exact hm.mono' me.aestronglyMeasurable (dom.mono (fun w h => by
    rw [Real.norm_of_nonneg (show 0 ≤ p.mass p.t w from measureReal_nonneg)]
    exact h))

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.PhysicalTests.localOn
#print axioms DS5.RealRows.Sign.PhysicalTests.of_dom

