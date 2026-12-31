import Unified.Theory05.LevyWhite
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d n : ℕ} {M : Fin d → ℝ≥0 → Ω → ℝ}
  {C : Fin d → Fin d → ℝ≥0 → ℝ} {t : ℕ → ℝ≥0}

/-- Restrict to a past event and compare finite measures by the characteristic
functions of all real projections, in the spirit of Unified.Couple.white_finite_law. -/
theorem vector_factor {ι : Type*} [Fintype ι] {Y : Ω → ι → ℝ} (hy : Measurable Y)
    {A : Set Ω} (h : ∀ c : ι → ℝ,
      (∫ ω in A, phase (∑ i, c i * Y ω i) ∂P) =
        (P.real A : ℂ) * ∫ ω, phase (∑ i, c i * Y ω i) ∂P) :
    (P.restrict A).map Y = P A • P.map Y := by
  classical
  have := Measure.smul_finite (P.map Y) (measure_ne_top P A)
  apply Measure.ext_of_charFunDual
  funext L
  let c (i : ι) := L (Pi.single i 1)
  have he (x : ι → ℝ) : L x = ∑ i, c i * x i := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [map_smul, smul_eq_mul, c, mul_comm]
  rw [charFunDual_apply,charFunDual_apply,integral_smul_measure,Complex.real_smul,
    integral_map hy.aemeasurable (by fun_prop),integral_map hy.aemeasurable (by fun_prop)]
  simp_rw [he]
  exact h c

def vector (M : Fin d → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (n : ℕ) (ω : Ω) (p : Fin n × Fin d) :=
  M p.2 (t (p.1.val+1)) ω - M p.2 (t p.1.val) ω

theorem vector_meas (had : ∀ i, Adapted F (M i)) (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (vector M t n) := by
  apply measurable_pi_iff.mpr
  intro p
  exact ((had p.2 (t (p.1.val+1))).mono (F.le _) le_rfl).sub
    ((had p.2 (t p.1.val)).mono (F.le _) le_rfl)

omit m in
theorem vector_sum (M : Fin d → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (c : Fin n × Fin d → ℝ) (ω : Ω) :
    (∑ p, c p * vector M t n ω p) =
      pathSum M (fun k i => if hk : k < n then c (⟨k,hk⟩,i) else 0) t n ω := by
  rw [Fintype.sum_prod_type,pathSum,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by simp only [increment,dite_eq_left k.isLt,vector]

theorem joint_vector (h : Joint M C F P) (had : ∀ i, Adapted F (M i))
    (ht : Monotone t) (n : ℕ) {A : Set Ω} (ha : MeasurableSet[F (t 0)] A) :
    (P.restrict A).map (vector M t n) = P A • P.map (vector M t n) := by
  apply vector_factor (vector_meas had t n)
  intro c
  let b := fun k i => if hk : k < n then c (⟨k,hk⟩,i) else 0
  have he := joint_path_event h b ht n (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ,probReal_univ,Complex.ofReal_one,one_mul] at he
  simp only [vector_sum]
  exact (joint_path_event h b ht n ha).trans (congrArg ((P.real A : ℂ) * ·) he.symm)

theorem joint_indep (h : Joint M C F P) (had : ∀ i, Adapted F (M i))
    (ht : Monotone t) (n : ℕ) :
    Indep (F (t 0)) (MeasurableSpace.comap (vector M t n) inferInstance) P := by
  rw [Indep_iff]
  intro A V ha hv
  obtain ⟨S,hs,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hv
  have hm := vector_meas had t n
  have he := congrArg (fun μ : Measure (Fin n × Fin d → ℝ) => μ S) (joint_vector h had ht n ha)
  simpa only [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),smul_apply,
    smul_eq_mul,inter_comm] using he

theorem white_indep {B : Fin d → NoiseSet} (h : WhiteTests M B F P)
    (ht : Monotone t) (n : ℕ) :
    Indep (F (t 0)) (MeasurableSpace.comap (vector M t n) inferInstance) P :=
  joint_indep h.joint h.adapted ht n

#print axioms white_indep
end Theory05.Levy
