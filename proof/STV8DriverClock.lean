import STV8DriverIntegral

/-! The inverse field vanishes off the image and keeps the same
clock on it. The indicator of the image is applied strictly after
the cut time, which makes the new field predictable. -/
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

def inverseField (D : Set Ω) (η : Ω → Ω) (g : Ω → ℝ≥0 → ℝ → ℝ) :=
  fun w r y => D.indicator (fun z => g (η z) r y) w

omit [IsProbabilityMeasure P] in
theorem Chart.field (c : Chart P F t S D θ η)
    (hg : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2))
    (early : ∀ z r y, r ∉ Ioc t v → g z r y = 0) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => inverseField D η g p.1.2 p.1.1 p.2) := by
  have md : MeasurableSet[F.predictable] (Ioi t ×ˢ D) :=
    @MeasurableSpace.measurableSet_generateFrom _ _ _ (Or.inr ⟨t,D,c.dst,rfl⟩)
  have mc := hg.comp (c.predictable.prodMap (@measurable_id ℝ (borel ℝ)))
  have hs : MeasurableSet[F.predictable.prod (borel ℝ)]
      ((Ioi t ×ˢ D) ×ˢ (univ : Set ℝ)) := md.prod (@MeasurableSet.univ ℝ (borel ℝ))
  convert mc.indicator hs using 1
  funext u
  rcases u with ⟨⟨r,w⟩,y⟩
  by_cases hd : w ∈ D
  · by_cases hr : t < r
    · simp [inverseField,hd,hr]
    · simp [inverseField,hd,hr,early _ r _ (fun h => hr h.1)]
  · simp [inverseField,hd]

omit m in
theorem inverse_clock {w : Ω} (hw : w ∈ D) (η : Ω → Ω) (g : Ω → ℝ≥0 → ℝ → ℝ)
    (j : Stable.Index) (r : ℝ≥0) :
    clk j (inverseField D η g) r w = clk j g r (η w) := by
  simp only [clk,inverseField,indicator_of_mem hw]

omit m in
theorem inverse_cut {w : Ω} (hw : w ∈ D) (η : Ω → Ω) (g : Ω → ℝ≥0 → ℝ → ℝ)
    (j : Stable.Index) (v : ℝ≥0) (n : ℕ) :
    cut (clk j (inverseField D η g)) v n w = cut (clk j g) v n (η w) := by
  simp only [FarPair.cut,inverse_clock hw]

def term (j : Stable.Index) (g : Ω → ℝ≥0 → ℝ → ℝ) (v : ℝ≥0) (n : ℕ) :=
  fun z p => stopped (fun w => ↑(cut (clk j g) v n w)) (mark g) (z,p)

omit m in
theorem term_eval (g : Ω → ℝ≥0 → ℝ → ℝ) (j : Stable.Index) (v : ℝ≥0) (n : ℕ)
    (w : Ω) (p : Point) :
    term j g v n w p = if 0 < p.1 ∧ p.1 ≤ FarPair.cut (clk j g) v n w then
        g w p.1 p.2.1 * max p.2.2 0 else 0 := by
  have eq : (w,p) ∈ untilSet (fun x => ↑(FarPair.cut (clk j g) v n x)) ↔
      0 < p.1 ∧ p.1 ≤ FarPair.cut (clk j g) v n w :=
    and_congr_right fun _ => WithTop.coe_le_coe
  unfold term stopped
  split_ifs with h
  · rw [indicator_of_mem (eq.mpr h)]
    rfl
  · exact indicator_of_notMem (mt eq.mp h) _

omit m in
theorem inverse_term (D : Set Ω) (η : Ω → Ω) (g : Ω → ℝ≥0 → ℝ → ℝ)
    (j : Stable.Index) (v : ℝ≥0) (n : ℕ) :
    term j (inverseField D η g) v n = pullPoint D η (term j g v n) := by
  funext w p
  by_cases hw : w ∈ D
  · rw [pullPoint,indicator_of_mem hw,term_eval,term_eval,inverse_cut hw]
    simp only [inverseField,indicator_of_mem hw]
  · rw [pullPoint,indicator_of_notMem hw,term_eval]
    simp [inverseField,hw]

omit m in
theorem term_early (early : ∀ z r y, r ∉ Ioc t v → g z r y = 0)
    (j : Stable.Index) (n : ℕ) (w : Ω) (p : Point) (h : p.1 ≤ t) :
    term j g v n w p = 0 := by
  rw [term_eval,early _ _ _ (fun hv => h.not_gt hv.1)]
  simp

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Chart.field
#print axioms DS5.RealRows.Sign.inverse_term
