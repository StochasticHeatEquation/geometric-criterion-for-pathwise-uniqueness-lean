import K3JumpLocal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Tail
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}


def rb : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
theorem rb_one : rb () = 1 := by simp [rb]

theorem jump_dom (hd : 0 < d) (sf : HasCompactSupport (⇑f))
    (nf : ∀ x, 0 ≤ f x) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (ph : Pred F H) (hc : ∀ᵐ w ∂P, clock a.val 0 T H w ≠ ∞)
    (pos : ∀ t w x, 0 ≤ H t w x)
    {M : ℝ≥0 → Ω → ℝ} (hM : Jump rb D H 0 T univ M) :
    let B := remove a 0 d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∃ J : ℝ≥0 → Ω → ℝ, (complete_driver D B).IsJump rb H 0 T J ∧
      ∀ᵐ w ∂Q, ∀ s, M s w ≤ J s w := by
  intro B Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  obtain ⟨J,hJ,h⟩ := vector_transfer hd sf nf rb ph hc hM
  refine ⟨J,hJ,?_⟩
  let b := rb
  let i := ()
  have hin : ∀ᵐ w ∂Q, Integrable (src f d T H w) (Theory05.Walsh.slab T) :=
    h.mono fun _ hw => hw.1
  let G := fun w s y => component b H i s w y
  let g := markedSlice G 0 T univ
  let k := markedSlice G 0 T B.carrierᶜ
  have mg : ∀ w, Measurable (fun p => g (w,p)) :=
    fun w => (hM.2.2 i).predictable.measurable.comp measurable_prodMk_left
  have hk : ∀ w p, p ∉ B.carrier → k (w,p) = g (w,p) := by
    intro w p h
    simp [g,k,markedSlice,indicator,h]
  have ig : ∀ᵐ w ∂Q, IntegrableOn (fun p => g (w,p)) B.carrier (intensity a) :=
    hin.mono fun w hw => (one_debt a hd sf nf ph (b i) (cost_int hw).1).1
  have j : (driver D B).Integral k (fun t w => ⟪b i,J t w⟫_ℝ) := hJ.2.2 i
  have h := compensated_all D B hq (ae_cond_mem (μ:=P) (absent_meas D B))
    (driver D B) rfl mg hk ig (hM.2.2 i).isIntegral j

  filter_upwards [h] with w hw s
  have he := hw s
  simp only [b,i,rb_one,Real.inner_apply,one_mul] at he
  rw [he]
  apply sub_le_self
  apply integral_nonneg
  intro p
  unfold g markedSlice
  apply indicator_nonneg
  intro z _
  simp only [G,component,b,i,rb_one,Real.inner_apply,one_mul]
  exact mul_nonneg (pos _ _ _) (le_max_right _ _)
#print axioms jump_dom
end SHEUnified.K3.Cut