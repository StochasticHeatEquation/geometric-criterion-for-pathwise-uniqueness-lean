import STV8SiteMass
import DS5R16Family

/-! The negative row uses the positive stopped state at the inverse
configuration on the exact image. The opening and the entire tail are
carried together. The state, not just its mass, agrees pathwise. -/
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

variable (p : Origin Ω K q J)

def mirror (D : Set Ω) (η : Ω → Ω) : Origin Ω K q J where
  t := p.t
  x := p.x
  tx := p.tx
  δ := D.indicator (fun w => p.δ (η w))
  tail := fun r => D.indicator (fun w => p.tail r (η w))
  hk := p.hk
  small := p.small

omit m in
theorem state (D : Set Ω) (η : Ω → Ω) (r : ℝ≥0) (w : Ω) :
    ((mirror p D η).ν r w).toMeasure =
      D.indicator (fun z => (p.ν r (η z)).toMeasure) w := by
  by_cases h : w ∈ D <;> by_cases ht : r = p.t <;>
    simp [Origin.ν,Origin.ball,mirror,h,ht,FiniteMeasure.restrict_measure_eq]

omit m in
theorem mass (D : Set Ω) (η : Ω → Ω) :
    (mirror p D η).mass = pullMass D η p.mass := by
  funext r w
  change ((mirror p D η).ν r w).toMeasure.real univ = _
  rw [state]
  by_cases h : w ∈ D <;> simp [pullMass,h,Origin.mass]

omit m in
theorem test (D : Set Ω) (η : Ω → Ω) (v : ℝ≥0) :
    (mirror p D η).test v = pullMass D η (p.test v) := by
  funext r w
  change (∫ y, FarPair.survival Wiener coord p.ball r v y ∂((mirror p D η).ν r w).toMeasure) = _
  rw [state]
  by_cases h : w ∈ D <;> simp [pullMass,h,Origin.test]

omit [IsProbabilityMeasure P] in
theorem right_of_states (rc : ∀ᵐ w ∂P, IsRightContinuousOn
    (fun r => p.ν r w) (Icc p.t 2)) : Right P p.t 2 p.mass := by
  filter_upwards [rc] with w hw u hu
  have h : Continuous (fun μ : State => (μ.mass:ℝ)) :=
    NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  change ContinuousWithinAt (fun r => total (p.ν r w)) _ _
  simp_rw [← DS5.Cut.total_mass]
  exact h.continuousAt.comp_continuousWithinAt (hw u hu)

variable {p} (z : Stopped P F p H a A)

def reflected (c : Chart P F p.t z.cut D θ η) : Stopped P F (mirror p D η) H a A where
  w := z.w
  wm := z.wm
  wb := z.wb
  cut := D
  mc := c.dst
  M := pullMass D η z.M
  mart := c.mart (Z:=z.M) z.mart
  mn := by
    intro u hu
    filter_upwards [c.pull (p:=fun w => 0 ≤ z.M u w) (z.mn u hu)] with w hw
    change 0 ≤ D.indicator (fun x => z.M u (η x)) w
    by_cases h : w ∈ D
    · rw [indicator_of_mem h]
      exact hw h
    · exact (indicator_of_notMem h _).symm.le
  exitBound := by
    have pos : 0 ≤ A * (s J)^a := by
      obtain ⟨w,hn,hb⟩ := ((z.mn p.t ⟨le_rfl,p.time⟩).and z.exitBound).exists
      exact hn.trans hb
    filter_upwards [c.pull (p:=fun w => z.M p.t w ≤ A * (s J)^a) z.exitBound] with w hw
    change D.indicator (fun x => z.M p.t (η x)) w ≤ _
    by_cases h : w ∈ D
    · exact (indicator_of_mem h _).le.trans (hw h)
    · exact (indicator_of_notMem h _).le.trans pos
  dom := by
    intro u hu
    rw [mass]
    filter_upwards [c.pull (p:=fun w => p.mass u w ≤ z.M u w) (z.dom u hu)] with w hw
    by_cases h : w ∈ D
    · simpa only [pullMass,indicator_of_mem h] using hw h
    · simp only [pullMass,indicator_of_notMem h,le_rfl]
  adapted := by
    intro r hr
    simp_rw [state]
    exact ((z.adapted r hr).comp (c.inverse r)).indicator (F.mono hr.1 _ c.dst)
  localTest := by
    intro v hv
    rw [test]
    exact c.loc (z.localTest v hv)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.reflected
#print axioms DS5.RealRows.Sign.right_of_states

