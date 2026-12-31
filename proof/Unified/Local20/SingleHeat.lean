import Unified.Local20.SingleState
import Unified.LipIndex

/-! A uniform-in-band discount bound by splitting each emitted heat
atom into a short initial interval and an exponentially small tail. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Couple.Lip (heatNorm atom_le)

theorem w_unit (η : ℝ≥0) {p : Plane} (hp : 0 ≤ p.1) : ‖w η p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (w_pos _ _).le,w,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr η.coe_nonneg) hp

theorem time_bound (η : ℝ≥0) (x : Conv.Space) :
    ∀ᵐ p ∂slab, ‖(w η • (x : Field)) p‖ ≤ ‖x p‖ := by
  filter_upwards [slab_time_ae] with p ht
  change ‖w η p * x p‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (w_unit η ht.1)

theorem time_mem (η : ℝ≥0) (x : Conv.Space) : MemLp (w η • (x : Field)) 2 slab := by
  have h := (Lp.memLp x).mono_measure slab_le
  exact h.of_le ((w_meas η).aestronglyMeasurable.smul h.aestronglyMeasurable) (time_bound η x)

def project (η : ℝ≥0) (x : Conv.Space) : Hilbert := (time_mem η x).toLp _

theorem time_ae (η : ℝ≥0) (x : Conv.Space) : project η x =ᵐ[slab] w η • (x : Field) :=
  (time_mem η x).coeFn_toLp

def timeLinear (η : ℝ≥0) : Conv.Space →ₗ[ℝ] Hilbert where
  toFun := project η
  map_add' x y := by
    apply Lp.ext
    filter_upwards [time_ae η (x+y),Lp.coeFn_add (project η x) (project η y),
      time_ae η x,time_ae η y,ae_mono slab_le (Lp.coeFn_add x y)] with p ha hb hc hd he
    rw [ha,hb,Pi.add_apply,hc,hd]
    change w η p * (x+y : Conv.Space) p = w η p * x p + w η p * y p
    rw [he,Pi.add_apply,mul_add]
  map_smul' c x := by
    change project η (c • x) = c • project η x
    apply Lp.ext
    filter_upwards [time_ae η (c • x),Lp.coeFn_smul c (project η x),
      time_ae η x,ae_mono slab_le (Lp.coeFn_smul c x)] with p ha hb hc hd
    rw [ha,hb,Pi.smul_apply,hc]
    change w η p * (c • x : Conv.Space) p = c * (w η p * x p)
    rw [hd,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def discount (η : ℝ≥0) : Conv.Space →L[ℝ] Hilbert :=
  (timeLinear η).mkContinuous 1 (by
    intro x
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne
    refine le_trans ?_ (eLpNorm_mono_measure _ slab_le)
    apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    filter_upwards [time_ae η x,time_bound η x] with p hp h
    change ‖project η x p‖ ≤ _
    rwa [hp])

theorem discount_ae (η : ℝ≥0) (x : Conv.Space) : discount η x =ᵐ[slab] w η • (x : Field) :=
  time_ae η x


theorem compare (η : ℝ≥0) (x y : Conv.Space)
    (h : ∀ᵐ p ∂slab, ‖w η p * x p‖ ≤ ‖y p‖) : ‖discount η x‖ ≤ ‖y‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp y).eLpNorm_lt_top.ne
  refine le_trans ?_ (eLpNorm_mono_measure _ slab_le)
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
  filter_upwards [discount_ae η x,h] with p hp hh
  rw [hp]
  exact hh

theorem split_atom (η d s : ℝ≥0) (x : ℝ) :
    ‖discount η (Conv.atom 1 s x)‖ ≤
      (heatNorm d + Real.exp (-(η:ℝ)*d) * heatNorm 1) * w η (s,x) := by
  let c := Real.exp (-(η:ℝ)*d)
  let b := w η (s,x)
  let A := Conv.atom (s+d) s x
  let B := Conv.atom 1 s x
  have hc : 0 < c := Real.exp_pos _
  have hb : 0 < b := w_pos _ _
  refine (compare η B (b • (A + c • B)) ?_).trans ?_
  · filter_upwards [ae_mono slab_le (Lp.coeFn_smul b (A + c • B)),
      ae_mono slab_le (Lp.coeFn_add A (c • B)),ae_mono slab_le (Lp.coeFn_smul c B),
      ae_mono slab_le (Conv.atom_ae (s+d) s x),ae_mono slab_le (Conv.atom_ae 1 s x)]
      with p h1 h2 h3 ha hb'
    change A p = _ at ha
    change B p = _ at hb'
    rw [h1,Pi.smul_apply,h2,Pi.add_apply,h3,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have hn : 0 ≤ B p := by rw [hb']; split <;> [exact heatKernel_nonneg _ _; exact le_rfl]
    have hm : 0 ≤ A p := by rw [ha]; split <;> [exact heatKernel_nonneg _ _; exact le_rfl]
    rw [Real.norm_of_nonneg (mul_nonneg (w_pos _ _).le hn),
      Real.norm_of_nonneg (mul_nonneg hb.le (add_nonneg hm (mul_nonneg hc.le hn)))]
    by_cases ht : (s:ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ)
    · by_cases hl : p.1 < ((s+d:ℝ≥0):ℝ)
      · have he : A p = B p := by rw [ha,hb',ite_eq_left ⟨ht.1,hl⟩,ite_eq_left ht]
        have hd : w η p ≤ b := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ht.1.le (neg_nonpos.mpr η.coe_nonneg))
        rw [he]
        exact (mul_le_mul_of_nonneg_right hd hn).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hc.le hn)) hb.le)
      · have hd : w η p ≤ b*c := by
          unfold b c w
          rw [← Real.exp_add,← mul_add]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (by simpa using le_of_not_gt hl) (neg_nonpos.mpr η.coe_nonneg))
        refine (mul_le_mul_of_nonneg_right hd hn).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hb.le
    · have hz : B p = 0 := hb'.trans (ite_eq_right ht)
      rw [hz,mul_zero,mul_zero,add_zero]
      exact mul_nonneg hb.le hm
  · rw [norm_smul,Real.norm_of_nonneg hb.le,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add
      (atom_le x (le_refl s) (le_refl (s+d))) ?_)) hb.le
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (atom_le x (bot_le : (0:ℝ≥0) ≤ s) (by simp)) hc.le

def Small (η : ℝ≥0) (δ : ℝ) := ∀ (s : ℝ≥0) (x : ℝ),
  ‖discount η (Conv.atom 1 s x)‖ ≤ δ * w η (s,x)

theorem small {δ : ℝ} (hd : 0 < δ) : ∃ η : ℝ≥0, Small η δ := by
  have h : Continuous heatNorm := by unfold heatNorm; fun_prop
  have hn : heatNorm 0 < δ/2 := by simpa [heatNorm] using half_pos hd
  obtain ⟨d,h1,h2⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ≥0), 0 < d from self_mem_nhdsWithin).and
    (((h.tendsto 0).eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds)).exists
  have hd' : 0 < (d:ℝ) := NNReal.coe_pos.mpr h1
  have ht : Tendsto (fun t : ℝ => Real.exp (-t * d) * heatNorm 1) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_mul_const hd')).mul_const (heatNorm 1)
  obtain ⟨t,ht0,ht'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hd)))).exists
  refine ⟨t.toNNReal,fun s x => (split_atom _ d s x).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (w_pos _ _).le
  rw [Real.coe_toNNReal _ ht0]
  linarith

end Unified.Local20.Single
