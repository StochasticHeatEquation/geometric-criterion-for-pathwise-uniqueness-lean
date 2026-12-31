import Unified.LinearInputs16.ProjectTensor

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable (Q : Spatial →L[ℝ] Spatial)

theorem read_summable (X : VSpatial) :
    Summable (fun i : Conv.indices => ‖read (Conv.basis i) X‖ ^ 2) := by
  have h : (∑' i : Conv.indices, ((‖read (Conv.basis i) X‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
    simp only [ENNReal.coe_pow]
    change (∑' i : Conv.indices, ‖read (Conv.basis i) X‖ₑ ^ 2) ≠ ∞
    rw [← read_parseval_en]
    simp
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)

theorem lift_summable (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (X : VSpatial) :
    Summable (fun i : Conv.indices => embed (Conv.basis i) (Q (read (Conv.basis i) X))) := by
  change Summable (fun i : Conv.indices => embIso i (Q (read (Conv.basis i) X)))
  apply (orthogonal.summable_iff_norm_sq_summable _).mpr
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => pow_le_pow_left₀ (norm_nonneg _) (hQ _) 2) (read_summable X)

def lift (X : VSpatial) : VSpatial :=
  ∑' i : Conv.indices, embed (Conv.basis i) (Q (read (Conv.basis i) X))

theorem lift_read (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (X : VSpatial) (i : Conv.indices) :
    read (Conv.basis i) (lift Q X) = Q (read (Conv.basis i) X) := by
  classical
  have hs := (read (Conv.basis i)).hasSum (lift_summable Q hQ X).hasSum
  have he (j : Conv.indices) : read (Conv.basis i) (embed (Conv.basis j) (Q (read (Conv.basis j) X))) =
      if j = i then Q (read (Conv.basis i) X) else 0 := by
    rw [read_embed]
    split_ifs with hj
    · subst j
      rw [real_inner_self_eq_norm_sq,Conv.basis.orthonormal.norm_eq_one]
      simp
    · rw [Conv.basis.orthonormal.inner_eq_zero (Ne.symm hj),zero_smul]
  simp only [he] at hs
  exact hs.unique (hasSum_ite_eq i (Q (read (Conv.basis i) X)))

theorem read_injective : Function.Injective (fun X : VSpatial => fun i : Conv.indices => read (Conv.basis i) X) := by
  intro X Y h
  have he : ∀ i : Conv.indices, read (Conv.basis i) X =ᵐ[volume] read (Conv.basis i) Y := fun i => by
    have hh : read (Conv.basis i) X = read (Conv.basis i) Y := congrFun h i
    rw [hh]
  have hr : ∀ i : Conv.indices, ∀ᵐ y ∂volume, ⟪Conv.basis i,X y⟫ = ⟪Conv.basis i,Y y⟫ :=
    fun i => (read_ae (Conv.basis i) X).symm.trans ((he i).trans (read_ae (Conv.basis i) Y))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hr] with y hy
  apply Conv.basis.repr.injective
  ext i
  simpa only [HilbertBasis.repr_apply_apply] using hy i

theorem lift_bound (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (X : VSpatial) :
    ‖lift Q X‖ ≤ ‖X‖ := by
  have h : ‖lift Q X‖ₑ ^ 2 ≤ ‖X‖ₑ ^ 2 := by
    rw [read_parseval_en,read_parseval_en X]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [lift_read Q hQ]
    exact pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.mpr (hQ _)) 2
  have hh := ENNReal.toReal_mono (by simp : ‖X‖ₑ ^ 2 ≠ ∞) h
  simp only [ENNReal.toReal_pow,toReal_eNorm] at hh
  nlinarith [norm_nonneg (lift Q X),norm_nonneg X]

def liftL (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) : VSpatial →L[ℝ] VSpatial :=
  LinearMap.mkContinuous
    { toFun := lift Q
      map_add' := by
        intro X Y
        apply read_injective
        funext i
        simp only [lift_read Q hQ,map_add]
      map_smul' := by
        intro r X
        apply read_injective
        funext i
        simp only [lift_read Q hQ,map_smul,RingHom.id_apply] }
    1 (fun X => by
      change ‖lift Q X‖ ≤ 1 * ‖X‖
      rw [one_mul]
      exact lift_bound Q hQ X)

theorem liftL_apply (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (X : VSpatial) : liftL Q hQ X = lift Q X := rfl

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.liftL
#print axioms Unified.LinearInputs16.Project.lift_read
#print axioms Unified.LinearInputs16.Project.lift_bound
