import DS5Rank
import SheTheorem.WhiteNoise
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Variance

/-! Orthogonal projection onto the normalized rectangular direction in
    the actual production white-noise law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

def rect : NoiseSet where
  carrier := box
  measurable := measurableSet_Icc.prod measurableSet_Icc
  nonnegTime _ hp := le_trans (by norm_num : (0:ℝ) ≤ 1/4) hp.1.1
  finiteVolume := by
    unfold box
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne

theorem rect_mass : volume.real rect.carrier = (1:ℝ)/8 := by
  change volume.real (Icc (1/4:ℝ) (1/2) ×ˢ Icc (-(1/4):ℝ) (1/4)) = _
  rw [Measure.volume_eq_prod,measureReal_prod_prod,volume_real_Icc_of_le (by norm_num),
    volume_real_Icc_of_le (by norm_num)]
  norm_num

def normalizer := (sqrt (volume.real rect.carrier))⁻¹
theorem normalizer_sq : normalizer^2 * volume.real rect.carrier = 1 := by
  rw [normalizer,inv_pow,sq_sqrt measureReal_nonneg,rect_mass]
  norm_num

def coordinate (ω : Ω) := normalizer * W.value rect ω
def overlap (A : NoiseSet) := normalizer * volume.real (A.carrier ∩ rect.carrier)
def residual (A : NoiseSet) (ω : Ω) := W.value A ω - overlap A * coordinate W ω

theorem coordinate_meas : Measurable (coordinate W) :=
  measurable_const.mul (W.measurable _)
theorem residual_meas (A : NoiseSet) : Measurable (residual W A) :=
  (W.measurable A).sub (measurable_const.mul (coordinate_meas W))

theorem coordinate_law : HasLaw (coordinate W) standard P := by
  obtain ⟨v,hv,h⟩ := W.marginal rect
  have hl : HasLaw (W.value rect) (gaussianReal 0 v) P := ⟨(W.measurable _).aemeasurable,h⟩
  have e : (NNReal.mk (normalizer^2) (sq_nonneg _)) * v = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul,hv,NNReal.coe_one]
    exact normalizer_sq
  have out := gaussianReal_const_mul hl normalizer
  rw [mul_zero,e] at out
  exact out

theorem coordinate_indep : Indep (MeasurableSpace.comap (coordinate W) inferInstance) (F 0) P := by
  have h : Measurable[futureNoise W.value 0] (W.value rect) :=
    Measurable.of_comap_le (le_iSup
      (fun A : {A : NoiseSet // ∀ p ∈ A.carrier, ((0:ℝ≥0):ℝ) < p.1} =>
        MeasurableSpace.comap (W.value A.val) inferInstance)
      ⟨rect,fun p hp => lt_of_lt_of_le (by norm_num : ((0:ℝ≥0):ℝ) < 1/4) hp.1.1⟩)
  have hx : Measurable[futureNoise W.value 0] (coordinate W) := measurable_const.mul h
  exact indep_of_indep_of_le (W.future 0).symm hx.comap_le le_rfl

theorem white_gaussian : IsGaussianProcess W.value P := by
  classical
  constructor
  intro I
  let X := fun ω => I.restrict (W.value · ω)
  have hm : Measurable X := measurable_pi_iff.mpr fun i => W.measurable i.val
  refine ⟨hm.aemeasurable,isGaussian_of_map_eq_gaussianReal ?_⟩
  intro L
  let e := (Fintype.equivFin I).symm
  let c (i : Fin (Fintype.card I)) := L (Pi.single (e i) 1)
  have he (x : I → ℝ) : L x = ∑ i, c i * x (e i) := by
    have hd : x = ∑ i, x (e i) • Pi.single (e i) (1:ℝ) := by
      rw [show (∑ i, x (e i) • Pi.single (e i) (1:ℝ)) =
          ∑ i, x i • Pi.single i (1:ℝ) from e.sum_comp (fun i => x i • Pi.single i (1:ℝ))]
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hd,map_sum]
    simp only [map_smul,smul_eq_mul,c,mul_comm]
  obtain ⟨v,_,h⟩ := W.gaussian _ (fun i => (e i).val) c
  refine ⟨0,v,?_⟩
  change (P.map X).map L = _
  rw [Measure.map_map L.continuous.measurable hm,
    show L ∘ X = (fun ω => ∑ i, c i * W.value (e i).val ω) from funext fun ω => he (X ω)]
  exact h

theorem white_var (A : NoiseSet) : Var[W.value A; P] = volume.real A.carrier := by
  rw [variance_eq_integral (W.measurable A).aemeasurable,W.centered]
  simpa only [sub_zero] using (W.secondMoment A).2

theorem white_cov (A B : NoiseSet) : cov[W.value A,W.value B;P] =
    volume.real (A.carrier ∩ B.carrier) := by
  have i := (W.secondMoment A).1
  have j := (W.secondMoment B).1
  have h := (W.sum_secondMoment ![A,B] (fun _ => 1)).2
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,
    inter_self,inter_comm B.carrier A.carrier] at h
  have k := variance_add i j
  rw [white_var,white_var,variance_eq_integral (i.add j).aemeasurable] at k
  simp only [Pi.add_apply] at k
  rw [integral_add (i.integrable (by norm_num)) (j.integrable (by norm_num)),W.centered,W.centered] at k
  simp only [add_zero,sub_zero,Pi.add_apply] at k
  linarith

theorem residual_cov (A : NoiseSet) : cov[residual W A,coordinate W;P] = 0 := by
  have hr := (W.secondMoment rect).1
  have hx : MemLp (coordinate W) 2 P := hr.const_mul _
  change cov[W.value A - overlap A • coordinate W,coordinate W;P] = 0
  rw [covariance_sub_left (W.secondMoment A).1 (hx.const_smul _) hx,
    covariance_smul_left]
  unfold coordinate
  rw [covariance_const_mul_right,covariance_const_mul_right,covariance_const_mul_left,
    white_cov,white_cov,inter_self]
  unfold overlap
  linear_combination -normalizer * volume.real (A.carrier ∩ rect.carrier) * normalizer_sq

theorem residual_process :
    IsGaussianProcess (Sum.elim (residual W) (fun _ : Unit => coordinate W)) P := by
  classical
  apply (white_gaussian W).of_isGaussianProcess
  rintro (A|u)
  · refine ⟨{A,rect},
      { toFun := fun x => x ⟨A,by simp⟩ - overlap A * (normalizer * x ⟨rect,by simp⟩)
        map_add' := by intros; simp only [Pi.add_apply]; ring
        map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun _ => rfl⟩
  · refine ⟨{rect},
      { toFun := fun x => normalizer * x ⟨rect,by simp⟩
        map_add' := by intros; simp only [Pi.add_apply]; ring
        map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun _ => rfl⟩

theorem residual_indep : IndepFun (fun ω A => residual W A ω) (coordinate W) P := by
  have h := (residual_process W).indepFun_of_covariance_eq_zero
    (fun i => (residual_meas W i).aemeasurable)
    (fun _ => (coordinate_meas W).aemeasurable) (fun A _ => residual_cov W A)
  exact h.comp measurable_id (measurable_pi_apply ())

#print axioms coordinate_law
#print axioms coordinate_indep
#print axioms white_gaussian
#print axioms white_cov
#print axioms residual_indep
end DS5.Gauss
