import R6Corr
import R6Canonical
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

open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord WhiteData WhiteLaw)
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData}

theorem vector_shift {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {g : Ω → E} (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (Q : NoiseSet) {T : ℝ≥0} {H : ℝ≥0 → Sample W ν → ℝ → Conv.Space}
    {p : Tail.Pred (Canon.history W ν) H} {e : ∀ᵐ ω ∂law W ν, Tail.clock 2 0 T H ω ≠ ∞}
    {M : ℝ≥0 → Sample W ν → Conv.Space} {N : ℝ≥0 → Ω → Conv.Space}
    (j : Tail.Walsh (Canon.driver W ν) Conv.basis p e M) :
    let R := readPlus W ν g (unitCell Q)
    let G := fun t ω => H t (R ω)
    ∀ (q : Tail.Pred F G) (f : ∀ᵐ ω ∂P, Tail.clock 2 0 T G ω ≠ ∞),
      Tail.Walsh W Conv.basis q f N →
      ∀ᵐ ω ∂P, M T (R ω) = shiftVec Q T G ω + N T ω := by
  intro R G q f k
  have h := shift_at W ν hg hl (initial_indep W hg) Q j q f k
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i)),f] with ω he hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right,
    he i,corr_inner Q (during_lp q hw)]
  exact add_comm _ _

theorem white_horizon (hξ : 0 < ξ) (hγ : 1/2 ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (Q : NoiseSet) (T : ℝ≥0) :
    let z := fun ω => r (μ,edit Q (whiteRecord W ω))
    let v := leftDensity (Strong.track z)
    let H := Conv.integrand T 1 (amplitude (whole hξ).scheme γ v)
    ∃ (p : Tail.Pred F H) (f : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞)
      (M : ℝ≥0 → Ω → Conv.Space), Tail.Walsh W Conv.basis p f M ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal ω z.2 : ℝ) =
        HeatStart.evolve μ z.1 z.2 + shiftVec Q T H ω z + M T ω z := by
  intro z v H
  let g := fun _ : Ω => ()
  let ν := P.map g
  let : IsProbabilityMeasure ν := map_probability (show Measurable g from measurable_const)
  let R := readPlus W ν g (unitCell Q)
  let z' := fun ω => r (μ,whiteRecord (Canon.driver W ν) ω)
  have hz : z = z' ∘ R := funext fun ω =>
    congrArg (fun e => r (μ,e)) (project_record W ν Q ω).symm
  unfold H v
  rw [hz]
  obtain ⟨p,e,M,j,k,q,f⟩ := project_clock W ν hξ hγ hr μ Q T rfl
  obtain ⟨N,kN⟩ := Tail.walsh_exists Conv.basis W q f
  refine ⟨q,f,N,kN,?_⟩
  have h := vector_shift W ν (g:=g) measurable_const rfl Q j q f kN
  let H' := Conv.integrand T 1 (amplitude (whole hξ).scheme γ (leftDensity (Strong.track (z' ∘ R))))
  have em : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [Conv.spaceTime_eq]
    exact Measure.restrict_le_self
  filter_upwards [h,k] with ω hω he
  filter_upwards [he,ae_mono em (Lp.coeFn_add (shiftVec Q T H' ω) (N T ω))] with x hx hN
  change _ = HeatStart.evolve μ x.1 x.2 + shiftVec Q T H' ω x + N T ω x
  apply hx.trans
  rw [hω,add_assoc]
  exact congrArg (HeatStart.evolve μ x.1 x.2 + ·) hN

end DotCM.Fields
#check @DotCM.Fields.vector_shift
#print axioms DotCM.Fields.vector_shift
#check @DotCM.Fields.white_horizon
#print axioms DotCM.Fields.white_horizon
