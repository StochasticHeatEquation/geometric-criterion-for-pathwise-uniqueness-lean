import Unified.Theory10.HeatTest

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}

/-- A finite random mass need not have a uniform bound. Rescale by
one plus its mass only to use the finite-kernel integral theorem. -/
theorem massRead_meas (hf : Measurable f) :
    Measurable (Function.uncurry (massRead f)) := by
  let μ := fun p : ℝ≥0 × FiniteMeasure ℝ => p.2.toMeasure
  have hm : Measurable μ := measurable_subtypeVal.comp measurable_snd
  let r := fun p => μ p univ + 1
  have hr : Measurable r :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm).add measurable_const
  have hp (p) : r p ≠ 0 := by unfold r; positivity
  have ht (p) : r p ≠ ∞ := ENNReal.add_ne_top.mpr ⟨measure_ne_top p.2.toMeasure _,by simp⟩
  let κ : Kernel (ℝ≥0 × FiniteMeasure ℝ) ℝ :=
    ⟨fun p => (r p)⁻¹ • μ p, Measure.measurable_of_measurable_coe _ fun s hs =>
      hr.inv.mul ((Measure.measurable_coe hs).comp hm)⟩
  let : IsFiniteKernel κ := by
    refine ⟨1,by simp,?_⟩
    intro p
    change (r p)⁻¹ * μ p univ ≤ 1
    exact (mul_le_mul_right (show μ p univ ≤ r p from le_self_add) _).trans_eq
      (ENNReal.inv_mul_cancel (hp p) (ht p))
  have h : Measurable (fun q : (ℝ≥0 × FiniteMeasure ℝ) × ℝ => f (q.1.1,q.2)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have h' := (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  convert hr.ennreal_toReal.mul h' using 1
  funext p
  change (∫ y, f (p.1,y) ∂μ p) = (r p).toReal * ∫ y, f (p.1,y) ∂(r p)⁻¹ • μ p
  rw [integral_smul_measure,smul_eq_mul,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel (hp p) (ht p),ENNReal.toReal_one,one_mul]

def impulseTest (f : ℝ≥0 × ℝ → ℝ) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :=
  massRead f r.untopA μ

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stopped_read_meas (hτ : IsStoppingTime F τ) {X : Ω → ℝ}
    (hx : Measurable[hτ.measurableSpace] X) (S : ℝ≥0) :
    Measurable[F S] (fun ω => if τ ω ≤ (S : WithTop ℝ≥0) then X ω else 0) := by
  intro s hs
  have he := ((hτ.measurableSet _).mp (hx hs)).2 S
  have h0 : MeasurableSet[F S] ((fun _ : Ω => (0:ℝ)) ⁻¹' s) := measurable_const hs
  convert he.union (h0.inter (hτ S).compl) using 1
  ext ω
  simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
  split <;> tauto

variable {n : ℕ} (I : Inserts F n)
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem impulse_meas (hf : Measurable f) (S : ℝ≥0) :
    Measurable[F S] (impulseRead S I (impulseTest f)) := by
  unfold impulseRead
  exact Finset.measurable_fun_sum _ fun i _ =>
    stopped_read_meas (I.stop i) ((massRead_meas hf).comp
      ((I.stop i).measurable.untopA.prodMk (I.known i))) S

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem impulse_now (S : ℝ≥0) (φ : ℝ → ℝ) (ω : Ω) :
    impulseRead S I (impulseTest (heatTest S φ)) ω =
      (∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
        impulseTest (heatTest S φ) (I.time i ω) (I.mass i ω) else 0) +
      ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ y, φ y ∂(I.mass i ω).toMeasure else 0 := by
  rw [impulse_split]
  have ht : (S : WithTop ℝ≥0).untopA = S := by
    exact WithTop.untopA_eq_untop (show (S : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact (congrArg (fun t => massRead (heatTest S φ) t (I.mass i ω)) ht).trans
      (massRead_now _ _ _)
  exact rfl

end Unified.Theory10
