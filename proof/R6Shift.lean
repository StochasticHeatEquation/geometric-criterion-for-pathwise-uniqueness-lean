import R5WhiteResult
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv DotCM.Canon
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {g : Ω → E}
    {H : ℝ≥0 → Sample W ν → ℝ → Conv.Space} {T : ℝ≥0}
    {M : ℝ≥0 → Sample W ν → Conv.Space} {N : ℝ≥0 → Ω → Conv.Space}
    {p : Tail.Pred (Canon.history W ν) H} {e : ∀ᵐ ω ∂law W ν, Tail.clock 2 0 T H ω ≠ ∞}

def corr (Q : NoiseSet) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → Conv.Space)
    (ω : Ω) (y : Conv.Space) :=
  Real.sqrt 2 * directionIntegral (unitCell Q) (fun t w z => ⟪y,Tail.window 0 T H t w z⟫_ℝ) ω T

theorem shift_at (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) (Q : NoiseSet) (j : Tail.Walsh (Canon.driver W ν) Conv.basis p e M) :
    let R := readPlus W ν g (unitCell Q)
    let K := fun t ω => H t (R ω)
    ∀ (q : Tail.Pred F K) (f : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞),
      Tail.Walsh W Conv.basis q f N →
      ∀ y : Conv.Space, ∀ᵐ ω ∂P, ⟪y,M T (R ω)⟫_ℝ = ⟪y,N T ω⟫_ℝ + corr Q T K ω y := by
  intro R K q f k y
  obtain ⟨r,a,h⟩ := j.scalarize y
  obtain ⟨r',a',h'⟩ := k.scalarize y
  obtain ⟨_,_,ht⟩ := readPlus_integral W ν hg hl hi (unitCell Q) r a
  have hR := readPlus_qmp W ν hg hl hi (unitCell Q)
  filter_upwards [hR.ae h,h',ht] with ω hw hx hy
  rw [hw T,hx T,hy T,mul_add]
  rfl

end DotCM.Fields
#check @DotCM.Fields.shift_at
#print axioms DotCM.Fields.shift_at
