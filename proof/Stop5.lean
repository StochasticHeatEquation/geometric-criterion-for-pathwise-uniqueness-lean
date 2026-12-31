import Tests5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
structure State where
  z : ℝ
  n : Measure ℝ
  nz : 0 ≤ z
  prob : IsProbabilityMeasure n
variable (A : Suite)
theorem small (q : ℕ → State) (hq : Tendsto (fun i => (q i).z) atTop (𝓝 0)) :
    Tendsto (fun i => P.test A (q i).z (q i).n) atTop (𝓝 0) := by
  have hh : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b →
      Tendsto (fun i => (q i).z * P.sharp b (q i).z) atTop (𝓝 0) := by
    intro b hb
    have h := (P.sharp_cont (one hb) 0 (mem_Ici.mpr le_rfl)).tendsto.comp
      (show Tendsto (fun i => (q i).z) atTop (𝓝[≥] 0) from tendsto_inf.mpr ⟨hq,tendsto_principal.mpr (Eventually.of_forall (fun i => mem_Ici.mpr (q i).nz))⟩)
    simpa only [zero_mul,Function.comp_def] using hq.mul h
  have hJ := (hh A.J A.j).norm
  have hW := (hh A.W A.w).norm
  obtain ⟨M,hM,hm⟩ := compact_bound (P.contR (one A.hB))
  have hB : Tendsto (fun i => P.H A.B (q i).z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun i => M*(q i).z) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := M)).mul hq)
    filter_upwards with i
    have h := (q i).nz
    rw [H]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_)
    · simp [abs_of_nonneg h]
    intro t ht
    rw [uIoc_of_le h] at ht
    have ht : t ∈ Icc (0:ℝ) (q i).z := ⟨ht.1.le,ht.2⟩
    rw [Real.norm_eq_abs,sharp,abs_mul,abs_of_nonneg (P.om ht.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.om ht.1).2).trans (hm _ (P.vr ht.1))
  have hψ : Tendsto (fun i => P.psi A (q i).z (q i).n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun i => ‖(q i).z * P.sharp A.S (q i).z‖ +
      ‖(q i).z * P.sharp A.J (q i).z‖ + ‖(q i).z * P.sharp A.W (q i).z‖) atTop (𝓝 0) by
      simpa using (((hh A.S A.s).norm.add hJ).add hW))
    filter_upwards with i
    let n := (q i).n
    have : IsProbabilityMeasure n := (q i).prob
    have hC : |C n| ≤ 1 := avg n (fun t => by rw [Real.norm_eq_abs];exact avg n (K_bound t))
    have hG : |G n| ≤ 1 := by
      apply avg
      intro t
      rw [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    unfold psi
    simp only [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hC
    · rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hG
  simpa only [test,sub_zero] using hψ.sub hB
#print axioms small
end Gen.Par
