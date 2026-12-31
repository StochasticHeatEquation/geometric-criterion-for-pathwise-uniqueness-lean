import Derivative5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

theorem tail (hz : 1 ≤ z) : P.Ω z ≤ P.Lambda^6 * z^(-(6*P.d)) := by
  have hp : 0 < z := by linarith
  have ha := P.lp
  have hd : 0 < z^P.d := by positivity
  have he : 1-P.v z = P.Lambda/(P.Lambda+z^P.d) := by
    unfold v
    field_simp
    ring
  have h : (P.Lambda/(P.Lambda+z^P.d))^6 ≤ (P.Lambda/z^P.d)^6 := by
    gcongr
    linarith
  rw [Ω,he]
  refine h.trans_eq ?_
  rw [div_pow,← Real.rpow_mul_natCast hp.le,Real.rpow_neg hp.le]
  push_cast
  rw [mul_comm P.d,div_eq_mul_inv]

theorem integrable (hb : ContDiff ℝ 1 b) :
    IntegrableOn (P.sharp b) (Ioi 0) := by
  have hc := P.sharp_cont hb
  have hl : IntegrableOn (P.sharp b) (Icc 0 1) := (hc.mono (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0)).integrableOn_Icc
  obtain ⟨M,hM,hm⟩ := compact_bound (P.contR hb)
  have hr := (integrableOn_Ioi_rpow_of_lt
    (show -(6*P.d) < -1 by linarith [P.dlow]) (show (0:ℝ)<1 by norm_num)).const_mul
      (P.Lambda^6*M)
  have hsub : Ioi (1:ℝ) ⊆ Ici 0 := fun _ h => mem_Ici.mpr (le_trans zero_le_one (mem_Ioi.mp h).le)
  have h' : IntegrableOn (P.sharp b) (Ioi 1) := by
    refine hr.mono' ((hc.mono hsub).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := hsub ht
    rw [Real.norm_eq_abs,sharp,abs_mul,abs_of_nonneg (P.om ht0).1]
    exact (mul_le_mul (P.tail (le_of_lt ht)) (hm _ (P.vr ht0)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  apply (hl.union h').mono_set
  intro t ht
  rcases le_or_gt t 1 with h|h
  · exact Or.inl ⟨le_of_lt ht,h⟩
  · exact Or.inr h

theorem H_bdd (hb : ContDiff ℝ 1 b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |P.H b t| ≤ M := by
  refine ⟨∫ z in Ioi (0:ℝ), ‖P.sharp b z‖,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro t ht
  rw [H,intervalIntegral.integral_of_le ht,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_measure
    (Measure.restrict_mono_set _ Ioc_subset_Ioi_self) (Eventually.of_forall (fun _ => norm_nonneg _))
    (P.integrable hb).norm)

theorem z_bdd (hb : ContDiff ℝ 1 b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |t * P.sharp b t| ≤ M := by
  obtain ⟨M,hM,hm⟩ := compact_bound (P.contR hb)
  refine ⟨(1+P.Lambda^6)*M,by positivity,?_⟩
  intro t ht
  have ht' : t*P.Ω t ≤ 1+P.Lambda^6 := by
    rcases le_or_gt t 1 with h|h
    · exact (mul_le_of_le_one_right ht (P.om ht).2).trans (h.trans (le_add_of_nonneg_right (by positivity)))
    · have e : t^(-(6*P.d)) ≤ t^(-(1:ℝ)) :=
        rpow_le_rpow_of_exponent_le h.le (by linarith [P.dlow])
      have hp : 0 < t := by linarith
      calc
        _ ≤ t * (P.Lambda^6*t^(-(1:ℝ))) :=
          mul_le_mul_of_nonneg_left ((P.tail h.le).trans
            (mul_le_mul_of_nonneg_left e (by positivity))) ht
        _ = P.Lambda^6 := by rw [Real.rpow_neg_one];field_simp
        _ ≤ _ := by linarith
  rw [sharp,← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg ht (P.om ht).1)]
  exact mul_le_mul ht' (hm _ (P.vr ht)) (abs_nonneg _) (by positivity)
#print axioms z_bdd
#print axioms H_bdd
end Gen.Par
