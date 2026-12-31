import Unified.WeakCutR3.PairClock
import Actual.StripHolder

/-! The deterministic estimate is the same for an incoming finite measure
and a space-time source. The density is an a.e. class on the open strip. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Conv Unified.Local17.Short Unified.Stable
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.Pair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {G : Set Ω}

variable {Y : Ω → ℝ≥0 → ℝ≥0∞} {d : Ω → ℝ × ℝ → ℝ≥0∞}
    {S : Ω → ℝ≥0∞} {K : ℝ≥0∞} {t : ℝ≥0}

def total (Y : Ω → ℝ≥0 → ℝ≥0∞) (d : Ω → ℝ × ℝ → ℝ≥0∞)
    (r t : ℝ≥0) (ω : Ω) :=
  (⨆ s ∈ Icc r t, Y ω s) + (∫⁻ z, d ω z ^ (2:ℝ) ∂strip r t)^(1/2:ℝ)

def Shape (γ : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (Y : Ω → ℝ≥0 → ℝ≥0∞) (d : Ω → ℝ × ℝ → ℝ≥0∞) (ω : Ω) : Prop :=
  Measurable (d ω) ∧ ∀ᵐ s ∂volume.restrict (Ioc (r:ℝ) T),
    (∫⁻ y, d ω (s,y)) ≤ Y ω s.toNNReal ∧
    ∀ᵐ y ∂volume, ‖H s.toNNReal ω y‖ₑ ≤ d ω (s,y) ^ γ

def Flow (r T : ℝ≥0) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space)
    (Y : Ω → ℝ≥0 → ℝ≥0∞) (d : Ω → ℝ × ℝ → ℝ≥0∞)
    (S : Ω → ℝ≥0∞) (ω : Ω) : Prop :=
  (∀ t ∈ Icc r T, Y ω t ≤ S ω + ‖J t ω‖ₑ) ∧
  ∃ I : Conv.Space, ‖I‖ₑ ≤ ENNReal.ofReal (C T) * S ω ∧
    ∀ᵐ z ∂strip r T, d ω z ≤ ‖(I + M T ω : Conv.Space) z‖ₑ

def factor (T : ℝ≥0) (a γ q : ℝ) := ((T:ℝ≥0∞)^(2-a*γ))^(q/a)

theorem factor_ne (T : ℝ≥0) (ha : 1 < a) (ha' : a ≤ 2) (hg : γ < 1) (hq : 0 < q) :
    factor T a γ q ≠ ∞ := by
  have hp := zero_lt_one.trans ha
  exact ENNReal.rpow_ne_top_of_nonneg (div_pos hq hp).le
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr
      ((mul_lt_of_lt_one_right hp hg).le.trans ha')) ENNReal.coe_ne_top)

omit m in
theorem interpolate {t : ℝ≥0} {D : ℝ × ℝ → ℝ≥0∞} {R : ℝ≥0∞}
    (hd : Measurable D) (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) (hq : 0 < q)
    (h1 : (∫⁻ z, D z ∂strip r t) ≤ (T:ℝ≥0∞) * R)
    (h2 : (∫⁻ z, D z ^ (2:ℝ) ∂strip r t) ≤ R ^ (2:ℝ)) :
    (∫⁻ z, D z ^ (a*γ) ∂strip r t) ^ (q/a) ≤ factor T a γ q * (R^q)^γ := by
  have ha0 := zero_lt_one.trans ha
  have hj : 1 ≤ a*γ := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hg
  have hj' : a*γ < 2 := (mul_lt_of_lt_one_right ha0 hg').trans_le ha'
  have hp := sub_pos.mpr hj'
  have he := sub_nonneg.mpr hj
  have hD (z) : D z ^ (a*γ) = D z ^ (2-a*γ) * (D z ^ (2:ℝ)) ^ (a*γ-1) := by
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_add_of_nonneg _ _ hp.le (mul_nonneg (by norm_num) he)]
    ring_nf
  have hu : (∫⁻ z, D z ^ (a*γ) ∂strip r t) ≤ (T:ℝ≥0∞)^(2-a*γ) * R^(a*γ) := by
    simp_rw [hD]
    apply (SHEClosed.Actual.Tight.product_powers (strip r t) hd (hd.pow_const (2:ℝ))
      hp he (by ring)).trans
    refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 hp.le) (ENNReal.rpow_le_rpow h2 he)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_assoc,← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ hp.le (mul_nonneg (by norm_num) he)]
    ring_nf
  apply (ENNReal.rpow_le_rpow hu (div_pos hq ha0).le).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq ha0).le,← ENNReal.rpow_mul (x:=R),
    ← ENNReal.rpow_mul (x:=R),show a*γ*(q/a)=q*γ by field_simp]
  rfl


omit m in
theorem clock_interp {ω : Ω} (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) (hq : 0 < q) (ht : t ≤ T)
    (hs : Shape γ r T H Y d ω) :
    Tail.clock a r t H ω ^ (q/a) ≤ factor T a γ q * (total Y d r t ω ^ q)^γ := by
  have hp := zero_lt_one.trans ha
  have sub : Ioc (r:ℝ) (t:ℝ) ⊆ Ioc (r:ℝ) (T:ℝ) :=
    Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)
  have hh := ae_restrict_of_ae_restrict_of_subset sub hs.2
  have hc : Tail.clock a r t H ω ≤ ∫⁻ z, d ω z ^ (a*γ) ∂strip r t := by
    rw [strip,restrict_Ioo_eq_restrict_Ioc,lintegral_prod _ (hs.1.pow_const _).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hh] with s h
    apply lintegral_mono_ae
    filter_upwards [h.2] with y hy
    rw [mul_comm a γ, ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow hy hp.le
  apply (ENNReal.rpow_le_rpow hc (div_pos hq hp).le).trans
  apply interpolate hs.1 ha ha' hg hg' hq
  · rw [strip,restrict_Ioo_eq_restrict_Ioc,lintegral_prod _ hs.1.aemeasurable]
    refine le_trans (b:=∫⁻ _s in Ioc (r:ℝ) (t:ℝ), total Y d r t ω)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with s hw he
      have hst : s.toNNReal ∈ Icc r t :=
        ⟨(Real.le_toNNReal_iff_coe_le (r.2.trans he.1.le)).mpr he.1.le,
         Real.toNNReal_le_iff_le_coe.mpr he.2⟩
      exact hw.1.trans ((le_iSup₂_of_le s.toNNReal hst le_rfl :
        _ ≤ ⨆ u ∈ Icc r t, Y ω u).trans le_self_add)
    rw [setLIntegral_const,Real.volume_Ioc,mul_comm]
    exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal
      ((sub_le_self _ r.2).trans (NNReal.coe_le_coe.mpr ht))).trans_eq
        (by rw [ENNReal.ofReal_coe_nnreal])) _
  · unfold total
    refine le_trans ?_ (ENNReal.rpow_le_rpow le_add_self (by norm_num : (0:ℝ) ≤ 2))
    rw [← ENNReal.rpow_mul,show (1/2:ℝ)*2 = 1 by norm_num, ENNReal.rpow_one]

theorem strip_vol (r t : ℝ≥0) : strip r t ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [strip,Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

theorem strip_sub (r : ℝ≥0) (ht : t ≤ T) : strip r t ≤ strip r T := by
  unfold strip
  refine Measure.prod_mono (Measure.restrict_mono_set _ ?_) le_rfl
  exact Ioo_subset_Ioo le_rfl (NNReal.coe_le_coe.mpr ht)

def front (T : ℝ≥0) := 1 + ENNReal.ofReal (C T)

theorem front_ne (T : ℝ≥0) : front T ≠ ∞ := by unfold front; finiteness

omit m in
theorem total_le {ω : Ω} {U : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → Conv.Space}
    (hr : r ≤ T) (ht : t ≤ T) (hs : Flow r T J M Y d S ω)
    (he : ∀ s ∈ Icc r t, J s ω = U s ω) (hu : U r ω = 0) (hv : V r ω = 0)
    (hM : ∀ᵐ z ∂strip r t, M T ω z = V T ω z) :
    total Y d r t ω ≤ front T * S ω + (Tail.maximum r T U ω + Tail.maximum r T V ω) := by
  obtain ⟨hm,I,hI,hi⟩ := hs
  have h1 : (⨆ s ∈ Icc r t, Y ω s) ≤ S ω + Tail.maximum r T U ω := by
    refine iSup₂_le fun s h => (hm s ⟨h.1,h.2.trans ht⟩).trans (add_le_add le_rfl ?_)
    refine le_iSup₂_of_le (s:ℝ)
      (show (s:ℝ) ∈ Icc (r:ℝ) (T:ℝ) from ⟨h.1,h.2.trans ht⟩) ?_
    rw [Real.toNNReal_coe,hu,sub_zero,he s h]
  have h2 : (∫⁻ z, d ω z ^ (2:ℝ) ∂strip r t) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (C T) * S ω + Tail.maximum r T V ω := by
    trans eLpNorm (I + V T ω : Conv.Space) 2 (strip r t)
    · have ha := ((Lp.memLp (I + V T ω)).mono_measure (strip_vol r t)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ha,
        ENNReal.toReal_ofNat]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply lintegral_mono_ae
      have hvol := ae_mono (strip_vol r t)
      filter_upwards [ae_mono (strip_sub r ht) hi,hM,hvol (Lp.coeFn_add I (M T ω)),
        hvol (Lp.coeFn_add I (V T ω))] with z hz he' h' h''
      simp only [h',Pi.add_apply,he'] at hz
      rw [h'',Pi.add_apply]
      exact ENNReal.rpow_le_rpow hz (by norm_num)
    trans ‖I + V T ω‖ₑ
    · rw [Lp.eNorm_def]
      exact eLpNorm_mono_measure _ (strip_vol r t)
    apply (eNorm_add_le _ _).trans
    refine add_le_add hI (le_iSup₂_of_le (T:ℝ)
      (show (T:ℝ) ∈ Icc (r:ℝ) (T:ℝ) from ⟨hr,le_rfl⟩) ?_)
    rw [Real.toNNReal_coe,hv,sub_zero]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [front,add_mul,one_mul,add_add_add_comm]

end SHEUnified.Group11.Pair
