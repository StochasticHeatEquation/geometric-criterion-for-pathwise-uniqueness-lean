import STV8DriverClock

/-! OnStable before labelling by a measurable success event. Exactly
the same clock, truncation sequence and closed time range as FarPair. -/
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

def StableTests (V : MarkedPRM j P F) (t : ℝ≥0) (B : ℝ≥0 → Set ℝ)
    (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ v ∈ Icc t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ),
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) ∧
    (∀ w r y, r ∉ Ioc t v → g w r y = 0) ∧
    (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
      z.2.1 ∈ Ioc t v → z.2.2 ∉ B z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
    (∀ᵐ w ∂P, clk j g v w < ∞) ∧
    ∀ n : ℕ, 0 < n → ∃ I : ℝ≥0 → Ω → ℝ, IsIntegral V (term j g v n) I ∧
      ∀ᵐ w ∂P, ∀ r ∈ Icc t v, r ≤ FarPair.cut (clk j g) v n w →
        X v r w = X v t w + (I r w - I t w)

theorem exact_tests {C c : ℝ} (e : FarPair.Label P F q H a K C c h) (V : MarkedPRM j P F) :
    FarPair.OnStable e V ↔ StableTests V e.t e.J e.X := Iff.rfl

theorem Chart.stable {B : ℝ≥0 → Set ℝ} {X : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (c : Chart P F t S D θ η)
    (same : ∀ w, (V.N w).restrict (later t) = (V.N (η w)).restrict (later t))
    (h : StableTests V t B X) :
    StableTests V t B (fun v => pullMass D η (X v)) := by
  intro v hv
  obtain ⟨g,hg,early,inside,finite,step⟩ := h v hv
  refine ⟨inverseField D η g,c.field hg early,?_,?_,?_,?_⟩
  · intro w r y hr
    by_cases hw : w ∈ D <;> simp [inverseField,hw,early _ r _ hr]
  · have h' := c.product (p:=fun z : Ω × ℝ≥0 × ℝ =>
      z.2.1 ∈ Ioc t v → z.2.2 ∉ B z.2.1 → g z.1 z.2.1 z.2.2 = 0) inside
    filter_upwards [h'] with z hz hr hy
    by_cases hw : z.1 ∈ D
    · exact (indicator_of_mem hw (fun w => g (η w) z.2.1 z.2.2)).trans (hz hw hr hy)
    · exact indicator_of_notMem hw _
  · filter_upwards [c.pull (p:=fun w => clk j g v w < ∞) finite] with w hw
    by_cases hd : w ∈ D
    · rw [inverse_clock hd]
      exact hw hd
    · have hj : 0 < j.val := zero_lt_one.trans j.property.1
      simp [clk,inverseField,hd,ENNReal.zero_rpow_of_pos hj]
  · intro n hn
    obtain ⟨I,hI,law⟩ := step n hn
    refine ⟨pullMass D η I,?_,?_⟩
    · rw [inverse_term]
      exact c.integral same (term_early early j n) hI
    · have h' := c.pull (p:=fun w => ∀ r ∈ Icc t v, r ≤ FarPair.cut (clk j g) v n w →
          X v r w = X v t w + (I r w - I t w)) law
      filter_upwards [h'] with w hw r hr before
      by_cases hd : w ∈ D
      · rw [inverse_cut hd] at before
        simpa only [pullMass,indicator_of_mem hd] using hw hd r hr before
      · simp [pullMass,hd]

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.exact_tests
#print axioms DS5.RealRows.Sign.Chart.stable
