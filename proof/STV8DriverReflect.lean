import STV8DriverView

/-! Carry both selected versions to the physical lower edit. The
underlying measure at every observation is the inverse image of the
same stopped state. -/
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

variable {p : Origin Ω K q J} {M : ℝ≥0 → Ω → ℝ}


omit [IsProbabilityMeasure P] in
theorem Chart.carry (c : Chart P F t S D θ η) {Z Y : ℝ≥0 → Ω → ℝ}
    (h : Z r =ᵐ[P] Y r) :
    pullMass D η Z r =ᵐ[P] pullMass D η Y r := by
  filter_upwards [c.pull (p:=fun w => Z r w = Y r w) h] with w hw
  by_cases hd : w ∈ D
  · simpa only [pullMass,indicator_of_mem hd] using hw hd
  · simp only [pullMass,indicator_of_notMem hd]

omit [IsProbabilityMeasure P] in
theorem Chart.rc (c : Chart P F t S D θ η) (h : Right P t v Z) :
    Right P t v (pullMass D η Z) := by
  filter_upwards [c.pull (p:=fun w => IsRightContinuousOn (fun r => Z r w) (Icc t v)) h] with w hw
  by_cases hd : w ∈ D
  · simpa only [pullMass,indicator_of_mem hd] using hw hd
  · intro r _
    simp only [pullMass,indicator_of_notMem hd]
    exact continuousWithinAt_const

def View.inverse (d : View V p M) (c : Chart P F p.t S D θ η)
    (same : ∀ w, (V.N w).restrict (later p.t) = (V.N (η w)).restrict (later p.t)) :
    View V (mirror p D η) (pullMass D η M) where
  live := pullMass D η d.live
  read := fun v => pullMass D η (d.read v)
  version := by
    intro r hr
    rw [mass]
    exact c.carry (d.version r hr)
  paired := by
    intro v hv r hr
    rw [test]
    exact c.carry (d.paired v hv r hr)
  rc := c.rc d.rc
  dom := by
    intro r hr
    filter_upwards [c.pull (p:=fun w => d.live r w ≤ M r w) (d.dom r hr)] with w hw
    by_cases hd : w ∈ D
    · simpa only [pullMass,indicator_of_mem hd] using hw hd
    · simp only [pullMass,indicator_of_notMem hd,le_rfl]
  xm := fun v hv r hr =>
    ((d.xm v hv r hr).comp (c.inverse r)).indicator (F.mono hr.1 _ c.dst)
  xn := by
    intro v hv
    filter_upwards [c.pull (p:=fun w => ∀ r ∈ Icc p.t v, 0 ≤ d.read v r w) (d.xn v hv)] with w hw r hr
    by_cases hd : w ∈ D
    · simpa only [pullMass,indicator_of_mem hd] using hw hd r hr
    · simp only [pullMass,indicator_of_notMem hd,le_rfl]
  loc := fun v hv => c.loc (d.loc v hv)
  drive := c.stable same d.drive

omit [IsProbabilityMeasure P] in
theorem Chart.cap (c : Chart P F t S D θ η) {C : ℝ} (pos : 0 ≤ C)
    (h : ∀ᵐ w ∂P, M t w ≤ C) :
    ∀ᵐ w ∂P, pullMass D η M t w ≤ C := by
  filter_upwards [c.pull (p:=fun w => M t w ≤ C) h] with w hw
  by_cases hd : w ∈ D
  · exact (indicator_of_mem hd _).le.trans (hw hd)
  · exact (indicator_of_notMem hd _).le.trans pos

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.View.inverse
#print axioms DS5.RealRows.Sign.Chart.cap
