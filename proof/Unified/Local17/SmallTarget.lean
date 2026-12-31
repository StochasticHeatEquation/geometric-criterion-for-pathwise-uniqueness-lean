import Unified.Local17.PositiveBoxes

/-! A one-step low-value input obtained directly from zoom access.
No recurrence of a Markov chain is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem tiny_target {d : ℝ} (hd : 0 < d) : ∃ π : State, Y π < d := by
  obtain ⟨μ⟩ := inhabited_state
  let a := d/2 / Y μ
  have ap := div_pos (half_pos hd) (yp μ)
  let ν : FM := ⟨ENNReal.ofReal a • (μ.val : Measure ℝ),by
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h : moment ν 128 = d/2 := by
    change (∫ x, heatKernel 128 x ∂(ENNReal.ofReal a • (μ.val : Measure ℝ))) = d/2
    rw [integral_smul_measure,ENNReal.toReal_ofReal ap.le,smul_eq_mul]
    exact div_mul_cancel₀ _ (yp μ).ne'
  have nz : ν ≠ 0 := by
    intro z
    rw [z,moment_zero] at h
    exact (half_pos hd).ne h
  exact ⟨⟨ν,nz⟩,h.trans_lt (half_lt_self hd)⟩

theorem small_access {K : Law} {k b M a : ℝ} (access : zoomAccess K k b)
    (hm : 0 < M) (ha : 0 < a) :
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box Y Z M,
      ENNReal.ofReal p ≤ transition K k b μ {ν | V ν ≤ a} := by
  by_cases ne : (box Y Z M).Nonempty
  · let d := a^(4:ℝ)/2
    have dp : 0 < d := by unfold d; positivity
    obtain ⟨π,hπ⟩ := tiny_target dp
    let g : Fin 0 → ℝ → ℝ := Fin.elim0
    let δ := min (Y π) d
    obtain ⟨p,hp,hits⟩ := access M hm ne π 0 g (fun i => i.elim0) (fun i => i.elim0)
      δ (lt_min (yp π) dp)
    refine ⟨p,hp,fun μ hμ => ?_⟩
    let A := {ν | V ν ≤ a}
    have ma : MeasurableSet A := measurableSet_le (measurable_weight my mz (1/4) 8) measurable_const
    have sub : neighborhood g π δ ⊆ Subtype.val '' A := by
      intro ν hν
      obtain ⟨lo,hi⟩ := lt_min_iff.mp hν.1
      have nz : ν ≠ 0 := by
        intro z
        rw [z,moment_zero,zero_sub,abs_neg,abs_of_pos (yp π)] at lo
        exact lt_irrefl _ lo
      let x : State := ⟨ν,nz⟩
      have u : Y x ≤ a^(4:ℝ) := by
        change moment ν 128 ≤ a^(4:ℝ)
        unfold d at hi hπ
        linarith [(abs_lt.mp hi).2]
      refine ⟨x, (weight_le yp zn (1/4) 8 x).trans ?_, rfl⟩
      apply (Real.rpow_le_rpow (yp x).le u (by norm_num : (0:ℝ) ≤ 1/4)).trans
      rw [← Real.rpow_mul ha.le, show (4:ℝ)*(1/4)=1 by norm_num,Real.rpow_one]
    change ENNReal.ofReal p ≤ transition K k b μ A
    rw [transition,Kernel.comapRight_apply' _ _ _ ma,Kernel.comap_apply,
      Kernel.map_apply _ (focus_meas _ _ _),Measure.map_apply (focus_meas _ _ _)
        ((MeasurableEmbedding.subtypeVal nonzero_meas).measurableSet_image.mpr ma)]
    exact (hits μ hμ).trans (measure_mono (preimage_mono sub))
  · exact ⟨1,one_pos,fun μ hμ => (ne ⟨μ,hμ⟩).elim⟩

end Unified.Local17.Physical
