import Actual.Averaged
import Weighted.Recovery

open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Gaussian SHEClosed.Joint Filter TopologicalSpace
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

theorem grid_bound (F : Filtration ℝ≥0 m) (X : Lp ℝ 2 P) (T : ℝ≥0)
    (q : ℕ → ℝ≥0) (hq : ∀ i, q i ≤ T) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ n, ε ≤ |P[(X : Ω → ℝ) | F (q n)] ω|} ≤ ‖X‖ₑ / ENNReal.ofReal ε := by
  have hi := (Lp.memLp X).integrable (by norm_num)
  let b : ℝ≥0 := ⟨ε,he.le⟩
  have hb := doob_condExp_countableGrid (P:=P) (F:=F) _ hi q T hq b
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr he).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm,show ENNReal.ofReal ε = b from @ENNReal.ofReal_coe_nnreal b]
  apply hb.trans
  rw [Lp.eNorm_def]
  apply le_trans _ (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable X).aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs,le_refl]

variable [F.IsComplete P] [F.IsRightContinuous] {u : Paths.Field Ω} {γ : ℝ} {W : WhiteNoise P F}

theorem part_diff (h : Multiplier W γ u) {f g : Test} (hf : Good f) (hg : Good g)
    (k : ℕ) {t T : ℝ≥0} (ht : t ≤ T) :
    P[((h.part hf k T - h.part hg k T : Lp ℝ 2 P) : Ω → ℝ) | F t] =ᵐ[P]
      fun ω => h.part hf k t ω - h.part hg k t ω := by
  let M := fun {φ : Test} (hφ : Good φ) => integralProcess W
    ((predictable_integrand h.predictable γ hφ.1).stopField (h.stopTime k)) (h.stopMem hφ k)
  have hm {φ : Test} (hφ : Good φ) : Martingale (M hφ) F P := integralProcess_martingale W _ _
  have he {φ : Test} (hφ : Good φ) (s) : ⇑(h.part hφ k s) =ᵐ[P] M hφ s := integralProcess_ae W _ _ s
  have h1 := (Lp.coeFn_sub (h.part hf k T) (h.part hg k T)).trans ((he hf T).sub (he hg T))
  exact (condExp_congr_ae h1).trans ((((hm hf).sub (hm hg)).condExp_ae_eq ht).trans
    ((he hf t).sub (he hg t)).symm)

theorem white_ucp (h : Multiplier W γ u) {f : ℕ → Test} {g : Test} {B : ℝ}
    (hf : ∀ n, Good (f n)) (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (T : ℝ≥0)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |h.noise t (f n) ω - h.noise t g ω|}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hp := ENNReal.half_pos hδ.ne'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp (h.stop_tail T) _ hp).exists
  let X := fun n => h.part (hf n) k T - h.part hg k T
  have hc : Tendsto X atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr (h.part_tendsto hf hb hg hl k T)
  have h1 : Tendsto (fun n => ‖X n‖ₑ) atTop (𝓝 0) := by
    simpa only [ofReal_norm, norm_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hc.norm
  have h2 := ENNReal.Tendsto.div_const h1 (Or.inr (ENNReal.ofReal_pos.mpr (half_pos he)).ne')
  rw [ENNReal.zero_div] at h2
  let q := fun n => min (denseSeq ℝ≥0 n) T
  have hq (i) : q i ≤ T := min_le_right _ _
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h2 _ hp] with n hn
  have hu := (grid_bound F (X n) T q hq (half_pos he)).trans hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add hk hu).trans_eq (ENNReal.add_halves δ)))
  filter_upwards [ae_all_iff.mpr fun i => part_diff h (hf n) hg k (hq i),
    ae_all_iff.mpr fun i => h.noise_part (hf n) k (q i),
    ae_all_iff.mpr fun i => h.noise_part hg k (q i)] with ω hw hx hy
  rintro ⟨t,ht,hgt⟩
  rcases lt_or_ge (Multiplier.baseStop γ u k ω) (T : WithTop ℝ≥0) with hs|hs
  · exact Or.inl hs
  right
  have hc' := ((h.noise_continuous (hf n) ω).sub (h.noise_continuous hg ω)).abs
  have hev : ∀ᶠ r in 𝓝[>] t, ε < |h.noise r (f n) ω - h.noise r g ω| :=
    hc'.continuousWithinAt.eventually (lt_mem_nhds hgt)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨_,⟨i,rfl⟩,hi,hi'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr)
  have heq : ε < |h.noise (q i) (f n) ω - h.noise (q i) g ω| := by
    rcases ht.eq_or_lt with e|e
    · rw [show q i = t from (min_eq_right (e ▸ hi.le : T ≤ denseSeq ℝ≥0 i)).trans e.symm]
      exact hgt
    · exact hr' ⟨lt_min hi e,(min_le_left _ _).trans_lt hi'⟩
  have hki := (WithTop.coe_le_coe.mpr (hq i)).trans hs
  rw [hx i hki,hy i hki,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at heq
  refine ⟨i,?_⟩
  unfold X
  rw [hw i]
  have hb' : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  linarith [mul_le_mul_of_nonneg_right hb' (abs_nonneg (h.part (hf n) k (q i) ω - h.part hg k (q i) ω))]

end SHEClosed.Actual
