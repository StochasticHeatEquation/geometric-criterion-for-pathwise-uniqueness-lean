import K3VectorDebt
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

#check @Restricted.jump_exists
#check @Tail.Pred
theorem vector_transfer (hd : 0 < d) (sf : HasCompactSupport (⇑f))
    (nf : ∀ x, 0 ≤ f x) (b : HilbertBasis ι ℝ E)
    (ph : Pred F H) (hc : ∀ᵐ w ∂P, clock a.val 0 T H w ≠ ∞)
    {M : ℝ≥0 → Ω → E} (hM : Jump b D H 0 T univ M) :
    let B := remove a 0 d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∃ J : ℝ≥0 → Ω → E, (complete_driver D B).IsJump b H 0 T J ∧
      ∀ᵐ w ∂Q, Integrable (src f d T H w) (Theory05.Walsh.slab T) ∧
        M T w = J T w + Real.sqrt 2 • ∫ z, src f d T H w z ∂Theory05.Walsh.slab T := by
  intro B Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  letI : (usual F (P[|absent D B])).IsComplete (completedLaw (P[|absent D B])) := usual_complete F _
  have rc : (usual F Q).IsRightContinuous := by infer_instance
  have hq : Q ≪ P := cond_absolutelyContinuous
  have hp : @Pred (NullMeasurableSpace Ω Q) _ E _ (usual F Q) H :=
    Measurable.mono ph (MeasurableSpace.prod_mono (pred_usual F Q) le_rfl) le_rfl
  obtain ⟨J,hJ⟩ := @Restricted.jump_exists (NullMeasurableSpace Ω Q) _ (completedLaw Q) _
    (usual F Q) a B.carrierᶜ E ι _ _ _ _ _ _ (complete_driver D B) b H 0 T _
    (usual_complete F Q) rc hp (hq.ae_le hc)
  refine ⟨J,hJ,?_⟩
  have hin : ∀ᵐ w ∂Q, Integrable (src f d T H w) (Theory05.Walsh.slab T) :=
    (hc.filter_mono hq.ae_le).mono fun w hw => src_int ph sf d hw
  have e (i : ι) : ∀ᵐ w ∂Q, ⟪b i,M T w⟫_ℝ =
      ⟪b i,J T w⟫_ℝ - ⟪b i,∫ p, cost f d T H w p ∂base 0 d⟫_ℝ := by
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
    filter_upwards [h,hin] with w hw iw
    exact (hw T).trans (congrArg (⟪b i,J T w⟫_ℝ - ·)
      (one_debt a hd sf nf ph (b i) (cost_int iw).1).2)
  filter_upwards [hin,ae_all_iff.mpr e] with w iw hw
  refine ⟨iw,?_⟩
  rw [(cost_int iw).2]
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right,inner_neg_right]
  exact hw i
#print axioms vector_transfer
end SHEUnified.K3.Cut