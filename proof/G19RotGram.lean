import G19RotValue
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
open Theory05.Walsh (mask mask_pred Global)
open Theory05.Walsh.Noise (global_mask After EventLaw)
open scoped symmDiff
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}
variable {r z H K : Scalar Ω}

def rotMask (D : Fin n → NoiseSet) (c : Fin n → ℝ) : Scalar Ω :=
  fun t w x => ∑ i, c i * mask (D i) t w x

theorem rotMask_pred (F : Filtration ℝ≥0 m) (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    PredictableField F (rotMask D c) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul (mask_pred F (D i)) (c i)

theorem rotMask_sum (D : Fin n → NoiseSet) (c : Fin n → ℝ) (p : ℝ × Ω × ℝ) :
    zeroExtendField (rotMask D c) p = ∑ i, c i * zeroExtendField (mask (D i)) p := by
  by_cases h : 0 ≤ p.1 <;> simp [rotMask,zeroExtendField,h]

theorem rotMask_mem (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Fin n → NoiseSet) (c : Fin n → ℝ) : Global P (rotMask D c) := by
  unfold Global
  simp_rw [show zeroExtendField (rotMask D c : Scalar Ω) =
      (fun p => ∑ i, c i * zeroExtendField (mask (D i)) p) from funext (rotMask_sum D c)]
  exact memLp_finsetSum Finset.univ fun i _ => (global_mask P (D i)).const_mul _

def rotDensity (D : Fin n → NoiseSet) (c : Fin n → ℝ) (p : ℝ × ℝ) :=
  ∑ i, c i * (D i).carrier.indicator (1 : ℝ × ℝ → ℝ) p

theorem rotDensity_mem (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    MemLp (rotDensity D c) 2 volume :=
  memLp_finsetSum Finset.univ fun i _ =>
    (memLp_indicator_const 2 (D i).measurable.nullMeasurableSet (1:ℝ)
      (.inr (D i).finiteVolume)).const_mul _

theorem rotDensity_eq (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    (∫ p, rotDensity D c p ^ 2) = Theory05.Levy.gram D c := by
  let f (i j : Fin n) (p : ℝ × ℝ) :=
    c i * c j * ((D i).carrier ∩ (D j).carrier).indicator (1 : ℝ × ℝ → ℝ) p
  have hi (i j : Fin n) : Integrable (f i j) volume :=
    (((integrable_indicator_iff ((D i).measurable.inter (D j).measurable)).mpr
      (integrableOn_const (C := (1:ℝ))
        (measure_ne_top_of_subset inter_subset_left (D i).finiteVolume))).const_mul _)
  have he : (∫ p, ∑ i, ∑ j, f i j p) = Theory05.Levy.gram D c := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => by
      unfold f
      rw [integral_const_mul, integral_indicator_one ((D i).measurable.inter (D j).measurable)]
  rw [← he]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change rotDensity D c p ^ 2 = ∑ i, ∑ j, f i j p
  rw [rotDensity,pow_two,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p ∈ (D i).carrier <;> by_cases g : p ∈ (D j).carrier <;>
    simp [f,indicator,h,g]

theorem rotDensity_eval (D : Fin n → NoiseSet) (c : Fin n → ℝ)
    (r : Scalar Ω) (w : Ω) (p : ℝ × ℝ) :
    zeroExtendField (rotMul (rotMask D c) r) (p.1,w,p.2) =
      rotDensity D c p * r p.1.toNNReal w p.2 := by
  have he : zeroExtendField (rotMask D c) (p.1,w,p.2) = rotDensity D c p := by
    simp only [rotMask_sum,Theory05.Walsh.Noise.mask_point,rotDensity]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p ∈ (D i).carrier <;> simp [indicator,Theory05.Walsh.Noise.point,h]
  rw [← he]
  by_cases h : 0 ≤ p.1 <;> simp [zeroExtendField,h,rotMul]

theorem rotGram (u : UnitWeights F 2 r z) (D : Fin n → NoiseSet) (c : Fin n → ℝ) (w : Ω) :
    pathSq (zeroExtendField (rotMul (rotMask D c) r)) w +
    pathSq (zeroExtendField (rotMul (rotMask D c) z)) w =
    Theory05.Levy.gram D c := by
  let φ := fun (A : Scalar Ω) (p : ℝ × ℝ) =>
    zeroExtendField (rotMul (rotMask D c) A) (p.1,w,p.2) ^ 2
  have hi (A : Scalar Ω) (hA : RotWeight F A) : Integrable (φ A) volume := by
    have hm := (rotMul_pred (rotMask_pred F D c) hA).measurable_zeroExtend
    apply (rotDensity_mem D c).integrable_sq.mono'
    · exact ((hm.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).pow_const (2 : ℕ)).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    dsimp only [φ]
    rw [Real.norm_of_nonneg (sq_nonneg _),rotDensity_eval,mul_pow]
    have h := abs_le.mp (hA.small p.1.toNNReal w p.2)
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [h.1,h.2])
  have he (A : Scalar Ω) (hA : RotWeight F A) :
      pathSq (zeroExtendField (rotMul (rotMask D c) A)) w = ∫ p, φ A p := by
    have hv := hi A hA
    rw [Measure.volume_eq_prod ℝ ℝ] at hv ⊢
    exact (integral_prod _ hv).symm
  obtain ⟨h1,h2⟩ := rot_weights u
  rw [he r h1,he z h2,← integral_add (hi r h1) (hi z h2),← rotDensity_eq]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have e := (u.2.2 p.1.toNNReal w p.2).2.2
  rw [Real.rpow_two,Real.rpow_two] at e
  simp only [φ,rotDensity_eval,mul_pow,← mul_add,e,mul_one]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotMask
#print axioms SHEUnified.Group19.Triangle.rotMask
#check @SHEUnified.Group19.Triangle.rotMask_pred
#print axioms SHEUnified.Group19.Triangle.rotMask_pred
#check @SHEUnified.Group19.Triangle.rotMask_sum
#print axioms SHEUnified.Group19.Triangle.rotMask_sum
#check @SHEUnified.Group19.Triangle.rotMask_mem
#print axioms SHEUnified.Group19.Triangle.rotMask_mem
#check @SHEUnified.Group19.Triangle.rotDensity
#print axioms SHEUnified.Group19.Triangle.rotDensity
#check @SHEUnified.Group19.Triangle.rotDensity_mem
#print axioms SHEUnified.Group19.Triangle.rotDensity_mem
#check @SHEUnified.Group19.Triangle.rotDensity_eq
#print axioms SHEUnified.Group19.Triangle.rotDensity_eq
#check @SHEUnified.Group19.Triangle.rotDensity_eval
#print axioms SHEUnified.Group19.Triangle.rotDensity_eval
#check @SHEUnified.Group19.Triangle.rotGram
#print axioms SHEUnified.Group19.Triangle.rotGram

