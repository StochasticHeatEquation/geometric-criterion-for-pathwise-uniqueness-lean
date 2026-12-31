import Unified.DotTakeover.Group13AbsorbingBefore
import Unified.DotTakeover.Group13AbsorbingRoot
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Close the cap estimate for the given strip. The initial term only
uses the mass at the chosen pole. The two stochastic inputs to the
budget argument are discharged by actual weighted stopped integrals. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Tail Unified.Stable Unified.Local17.Backward Unified.Theory12.HAP
open scoped NNReal ENNReal Unified.Conv
noncomputable section

namespace Group13.Absorbing


theorem kernel_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel t (x-y))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sub ht x)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _),integral_heatKernel_sub ht,ENNReal.ofReal_one]


def W (x : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (heatKernel (1-p.1) (x-p.2))

def coeff (b : ℝ) :=
  (Real.sqrt (2*Real.pi) + (Real.sqrt (2*Real.pi))⁻¹) / Real.sqrt b

def weightCost (b : ℝ) := ENNReal.ofReal (coeff b) * (1+2)

theorem weightCost_fin (b : ℝ) : weightCost b ≠ ∞ := by unfold weightCost; finiteness

theorem weight_dominates {t b : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 2) (z : ℝ) :
    heatKernel t z ^ b ≤
      (coeff b * (1 + (Real.sqrt t)⁻¹)) * heatKernel (t/b) z := by
  let c := Real.sqrt (2*Real.pi*t)
  let d := Real.sqrt (2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hs := Real.sqrt_pos.mpr hb
  have he : c = d * Real.sqrt t := Real.sqrt_mul (by positivity) t
  have h₀ : (c⁻¹)^b ≤ 1 + (c⁻¹)^2 := by
    rcases le_total c⁻¹ 1 with h|h
    · exact (Real.rpow_le_one (by positivity) h hb.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le h hb'
  have h₁ : (c⁻¹)^b * c ≤ (d+d⁻¹)*(1+(Real.sqrt t)⁻¹) := by
    apply (mul_le_mul_of_nonneg_right h₀ hc.le).trans
    rw [show (1+(c⁻¹)^2)*c = c+c⁻¹ by field_simp,he,mul_inv,mul_add,mul_one]
    exact add_le_add ((mul_le_of_le_one_right hd.le (Real.sqrt_le_one.mpr ht')).trans
      (le_add_of_nonneg_right (by positivity)))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd.le) (by positivity))
  have h₂ : (c⁻¹)^b ≤ coeff b * (1+(Real.sqrt t)⁻¹) * (c/Real.sqrt b)⁻¹ := by
    change _ ≤ ((d+d⁻¹)/Real.sqrt b) * _ * _
    rw [inv_div]
    convert (le_div_iff₀ hc).mpr h₁ using 1
    field_simp
  rw [heatKernel,ite_eq_left ht,heatKernel,ite_eq_left (div_pos ht hb),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul,
    show -(z^2)/(2*t)*b = -(z^2)/(2*(t/b)) by field_simp,
    ← mul_div_assoc (2*Real.pi) t b,Real.sqrt_div (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le

theorem W_meas (x : ℝ) : Measurable (W x) := by
  unfold W heatKernel
  refine Measurable.ennreal_ofReal (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.sub measurable_fst)) ?_ measurable_const)
  fun_prop

theorem power_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2) (x : ℝ) :
    (∫⁻ p, W x p ^ b ∂Clock.spaceTime 1) ≤ weightCost b := by
  have hm : Measurable (fun p => W x p ^ b) := (W_meas x).pow_const _
  rw [Clock.spaceTime,NNReal.coe_one,lintegral_prod _ hm.aemeasurable,
    ← restrict_Ioo_eq_restrict_Ioc]
  calc
    _ ≤ ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (coeff b) * (1+invLag 0 s) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      have ht := sub_pos.mpr hs.2
      have hd : 0 < (1-s)/b := div_pos ht hb
      let c := coeff b * (1+(Real.sqrt (1-s))⁻¹)
      have hc : 0 ≤ c := by unfold c coeff; positivity
      refine le_trans (b := ∫⁻ y, ENNReal.ofReal c *
        ENNReal.ofReal (heatKernel ((1-s)/b) (x-y))) ?_ ?_
      · apply lintegral_mono
        intro y
        change W x (s,y) ^ b ≤ ENNReal.ofReal c * ENNReal.ofReal (heatKernel ((1-s)/b) (x-y))
        rw [W, ENNReal.ofReal_rpow_of_nonneg (heatKernel_nonneg _ _) hb.le,
          ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal
          (weight_dominates ht (sub_le_self _ hs.1.le) hb hb' (x-y))
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, kernel_mass hd x,mul_one,
          invLag,indicator_of_mem hs]
        unfold c
        rw [ENNReal.ofReal_mul (by unfold coeff; positivity),
          ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
    _ ≤ weightCost b := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
        setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero,ENNReal.ofReal_one]
      exact mul_le_mul_right (add_le_add le_rfl
        ((setLIntegral_le_lintegral _ _).trans (lag_bound le_rfl zero_le_one))) _

def betaPole (a j : ℝ) := (a-j) * (2/(2-j))

theorem beta_range {a j : ℝ} (ha : a ≤ 2) (hj : 1 ≤ j) (h : j < a) :
    0 < betaPole a j ∧ betaPole a j ≤ 2 := by
  have ht := sub_pos.mpr (h.trans_le ha)
  unfold betaPole
  refine ⟨mul_pos (sub_pos.mpr h) (div_pos (by norm_num) ht),?_⟩
  rw [← mul_div_assoc, div_le_iff₀ ht]
  linarith

def obsCost (a j : ℝ) :=
  (weightCost (betaPole a j)) ^ (1/(2/(2-j))) *
    ((2:ℝ≥0∞) * (bridgeCost + 1)) ^ (j/2)

theorem obsCost_fin {a j : ℝ} (ha : a ≤ 2) (hj : 1 ≤ j) (h : j < a) :
    obsCost a j ≠ ∞ := by
  have ht := sub_pos.mpr (h.trans_le ha)
  have hp := zero_lt_one.trans_le hj
  exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (weightCost_fin _)).ne (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨bridgeCost_finite,ENNReal.one_ne_top⟩))).ne

theorem obs_bound {a j : ℝ} (ha : a ≤ 2) (hj : 1 ≤ j) (h : j < a)
    {m N E : ℝ≥0∞}
    (he : E ≤ 2 * (bridgeCost*m^2 + N^2)) :
    (weightCost (betaPole a j)) ^ (1/(2/(2-j))) * E ^ (j/2) ≤
      obsCost a j * (N^j + m^j) := by
  have hp := zero_lt_one.trans_le hj
  have hq : j/2 ≤ 1 := by linarith
  have hr : 0 ≤ j/2 := by positivity
  have h₁ : bridgeCost*m^2 + N^2 ≤ (bridgeCost+1)*(N^2+m^2) := by
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_right le_add_self _) le_self_add
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow
    (he.trans (mul_le_mul_right h₁ 2)) hr) _).trans ?_
  rw [← mul_assoc 2, ENNReal.mul_rpow_of_nonneg _ _ hr,← mul_assoc]
  have ht := ENNReal.rpow_add_le_add_rpow (N^2) (m^2) hr hq
  rw [← ENNReal.rpow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul,show 2*(j/2)=j by ring] at ht
  simp only [ENNReal.rpow_two] at ht
  exact mul_le_mul_right ht _

theorem unit_holder {a j : ℝ} (ha : a ≤ 2) (hj : 1 ≤ j) (h : j < a)
    (t : ℝ≥0) (ht : t ≤ 1) (x : ℝ) (U : ℝ × ℝ → ℝ≥0∞) (hm : Measurable U)
    {m N : ℝ≥0∞}
    (he : (∫⁻ p, (W x p * U p)^2 ∂Clock.spaceTime t) ≤ 2*(bridgeCost*m^2+N^2)) :
    (∫⁻ p, W x p ^ a * U p ^ j ∂Clock.spaceTime t) ≤ obsCost a j * (N^j+m^j) := by
  have hp := zero_lt_one.trans_le hj
  have ht' := sub_pos.mpr (h.trans_le ha)
  have hc : Real.HolderConjugate (2/(2-j)) (2/j) := by
    exact ⟨by field_simp; ring, by positivity, by positivity⟩
  have h₁ : Measurable (fun p => W x p ^ (a-j)) := (W_meas x).pow_const _
  have h₂ : Measurable (fun p => (W x p * U p)^j) := ((W_meas x).mul hm).pow_const _
  have hq := ENNReal.lintegral_mul_le_Lp_mul_Lq (Clock.spaceTime t) hc
    h₁.aemeasurable h₂.aemeasurable
  have hz (p : ℝ × ℝ) : W x p ^ (a-j) * (W x p * U p)^j = W x p ^ a * U p ^ j := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr h.le) hp.le, sub_add_cancel]
  simp only [Pi.mul_apply,hz,← ENNReal.rpow_mul,
    show j*(2/j) = 2 by field_simp,ENNReal.rpow_two,
    show 1/(2/j) = j/2 by field_simp] at hq
  have hμ : Clock.spaceTime t ≤ Clock.spaceTime 1 :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) le_rfl) le_rfl
  have hb := beta_range ha hj h
  refine hq.trans (le_trans ?_ (obs_bound ha hj h he))
  apply mul_le_mul_left
  exact ENNReal.rpow_le_rpow ((lintegral_mono' hμ le_rfl).trans
    (power_bound hb.1 hb.2 x)) (by positivity)

theorem bridge_cauchy {k q f : ℝ → ℝ≥0∞}
    (hk : Measurable k) (hq : Measurable q) (hf : Measurable f)
    (hp : ∀ z, f z ≠ 0) (ht : ∀ z, f z ≠ ∞) :
    (∫⁻ z, k z*q z)^2 ≤
      (∫⁻ z, f z*q z) * ∫⁻ z, (k z)^2 * (q z / f z) := by
  have h₁ : Measurable (fun z => (f z*q z)^(1/(2:ℝ))) := (hf.mul hq).pow_const _
  have h₂ : Measurable (fun z => (k z ^ 2 * (q z / f z))^(1/(2:ℝ))) :=
    ((hk.pow_const (2:ℕ)).mul (hq.div hf)).pow_const _
  have he (z : ℝ) :
      (f z*q z)^(1/(2:ℝ)) * (k z ^ 2 * (q z / f z))^(1/(2:ℝ)) = k z*q z := by
    have hm : f z*q z*(k z ^ 2 * (q z / f z)) = (k z*q z)^2 := by
      rw [mul_pow,show f z*q z*(k z ^ 2 * (q z / f z)) =
        k z^2 * (q z * (f z * (q z / f z))) by ac_rfl,
        ENNReal.mul_div_cancel (hp z) (ht z),sq (q z)]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hm,← ENNReal.rpow_two,
      ← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    h₁.aemeasurable h₂.aemeasurable
  simp only [Pi.mul_apply,he,← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,
    ENNReal.rpow_one] at h
  have hd := pow_le_pow_left₀ (by simp) h 2
  simp only [mul_pow,← ENNReal.rpow_mul_natCast,Nat.cast_ofNat,
    show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one] at hd
  exact hd

def startKernel (x z : ℝ) := ENNReal.ofReal (heatKernel 1 (x-z))
def smoothed (x : ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫⁻ z, ENNReal.ofReal (bridge x 0 z p) * ENNReal.ofReal (g z)

theorem bridge_joint (x : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (bridge x 0 q.2 q.1)) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  exact ((hm.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
    (1-p.1.1,x-p.1.2)) by fun_prop)).mul (hm.comp (show Measurable
      (fun p : (ℝ × ℝ) × ℝ => (p.1.1-0,p.1.2-p.2)) by fun_prop))).ennreal_ofReal

theorem smoothed_meas (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (smoothed x g) :=
  ((bridge_joint x).mul (hg.ennreal_ofReal.comp measurable_snd)).lintegral_prod_right'

theorem smoothed_energy (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫⁻ p, smoothed x g p ^ 2) ≤
      bridgeCost * (∫⁻ z, startKernel x z * ENNReal.ofReal (g z)) ^ 2 := by
  let f := startKernel x
  let q := fun z => ENNReal.ofReal (g z)
  let k := fun (p : ℝ × ℝ) (z : ℝ) => ENNReal.ofReal (bridge x 0 z p)
  have hk : Measurable (Function.uncurry k) := bridge_joint x
  have hf : Measurable f := by
    unfold f startKernel heatKernel
    simp only [ite_eq_left zero_lt_one]
    fun_prop
  have hq : Measurable q := hg.ennreal_ofReal
  have hp : ∀ z, f z ≠ 0 :=
    fun z => (ENNReal.ofReal_pos.mpr (heatKernel_pos zero_lt_one _)).ne'
  have ht : ∀ z, f z ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  let m := ∫⁻ z, f z * q z
  have hr : (∫⁻ p, smoothed x g p ^ 2) ≤
      ∫⁻ p, m * (∫⁻ z, k p z ^ 2 * (q z / f z)) := by
    apply lintegral_mono
    intro p
    have hpk : Measurable (k p) := hk.comp (measurable_const.prodMk measurable_id)
    exact bridge_cauchy hpk hq hf hp ht
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => k p.1 p.2 ^ 2 * (q p.2 / f p.2)) :=
    (hk.pow_const (2:ℕ)).mul ((hq.div hf).comp measurable_snd)
  apply hr.trans
  rw [lintegral_const_mul _ hm.lintegral_prod_right',lintegral_lintegral_swap hm.aemeasurable]
  have hs : (∫⁻ z, ∫⁻ p, k p z ^ 2 * (q z / f z)) ≤ bridgeCost * m := by
    rw [show m = ∫⁻ z, f z * q z from rfl, ← lintegral_const_mul' _ _ bridgeCost_finite]
    apply lintegral_mono
    intro z
    have hmz : Measurable (fun p => k p z ^ 2) :=
      (hk.comp (measurable_id.prodMk measurable_const)).pow_const (2:ℕ)
    have hz : (∫⁻ p, k p z ^ 2) ≤ f z ^ 2 * bridgeCost := by
      have h := bridge_energy x (v := 0) le_rfl zero_le_one z
      simp only [sub_zero,ENNReal.ofReal_pow (heatKernel_nonneg _ _)] at h
      have hn (p : ℝ × ℝ) : 0 ≤ bridge x 0 z p :=
        mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
      simp_rw [ENNReal.ofReal_pow (hn _)] at h
      exact h
    dsimp only
    rw [lintegral_mul_const _ hmz]
    refine (mul_le_mul_left hz _).trans_eq ?_
    rw [mul_comm _ bridgeCost,mul_assoc,sq,mul_assoc,
      ENNReal.mul_div_cancel (hp z) (ht z)]
  refine (mul_le_mul_right hs m).trans_eq ?_
  change m * (bridgeCost*m) = bridgeCost * m^2
  rw [mul_left_comm,sq]

theorem heat_lint {g : ℝ → ℝ} (hi : Integrable g) (hp : 0 ≤ᵐ[volume] g)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ENNReal.ofReal (heat s g x) =
      ∫⁻ y, ENNReal.ofReal (heatKernel s (x-y)) * ENNReal.ofReal (g y) := by
  have hh : 0 ≤ᵐ[volume] (fun y => heatKernel s (x-y)*g y) := by
    filter_upwards [hp] with y hy using mul_nonneg (heatKernel_nonneg _ _) hy
  rw [heat,ite_eq_right hs.ne',ofReal_integral_eq_lintegral_ofReal (slice hi hs x) hh]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (heatKernel_nonneg _ _)

theorem smoothed_eq {g : ℝ → ℝ} (hi : Integrable g) (hp : 0 ≤ᵐ[volume] g)
    (x : ℝ) (p : ℝ × ℝ) (ht : 0 < p.1) :
    smoothed x g p = W x p * ENNReal.ofReal (heat p.1 g p.2) := by
  rw [heat_lint hi hp ht,W,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  simp only [bridge,sub_zero,ENNReal.ofReal_mul (heatKernel_nonneg _ _),mul_assoc]

theorem output_square (Y : Conv.Space) : (∫⁻ p, ‖Y p‖ₑ^2) = ‖Y‖ₑ^2 := by
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (by norm_num) (Lp.aestronglyMeasurable _),ENNReal.toReal_ofNat,← ENNReal.rpow_mul_natCast]
  norm_num [ENNReal.rpow_two]

theorem sum_square (a b : ℝ≥0∞) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (by norm_num : (1:ℝ) ≤ 2)
  simpa only [ENNReal.rpow_two,show (2:ℝ)-1=1 by norm_num, ENNReal.rpow_one] using h

theorem observed_L2 (U D : ℝ × ℝ → ℝ≥0∞) (Y : Conv.Space) (t : ℝ≥0)
    (hm : Measurable D)
    (h : ∀ᵐ p ∂Clock.spaceTime t, U p ≤ D p + ‖Y p‖ₑ) :
    (∫⁻ p, U p ^ 2 ∂Clock.spaceTime t) ≤
      2 * ((∫⁻ p, D p ^ 2) + ‖Y‖ₑ^2) := by
  have hl : Clock.spaceTime t ≤ volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  refine le_trans (b := ∫⁻ p, 2 * (D p ^ 2 + ‖Y p‖ₑ ^ 2) ∂Clock.spaceTime t) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [h] with p hp
    exact (pow_le_pow_left₀ (by simp) hp 2).trans (sum_square _ _)
  refine (lintegral_mono' hl le_rfl).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left (hm.pow_const (2:ℕ)),output_square]

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {α γ x : ℝ} {g : ℝ → ℝ} {w : Ω} {t : ℝ≥0}

theorem path_budget (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < α) (ha' : α ≤ 2) (hj : 1 ≤ α*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hm : Measurable g) (hi : Integrable g) (hp : 0 ≤ᵐ[volume] g)
    (n : ℕ) {Y : Conv.Space}
    (h : ∀ᵐ p ∂Clock.spaceTime (capTime α γ x u n w),
      W x p * (u p.1.toNNReal w p.2 : ℝ≥0∞) ≤ smoothed x g p + ‖Y p‖ₑ) :
    budget α 0 (pole 1 x γ u) n w ≤ obsCost α (α*γ) *
      (‖Y‖ₑ ^ (α*γ) + ENNReal.ofReal (heat 1 g x ^ (α*γ))) := by
  have ha₀ := zero_lt_one.trans ha
  let τ := capTime α γ x u n w
  let U := fun p : ℝ × ℝ => (u p.1.toNNReal w p.2 : ℝ≥0∞)
  have hmU : Measurable U := by
    have heq : Clock.power u 1 w = U := by
      funext p
      simp only [Clock.power, U, ENNReal.rpow_one]
    rw [← heq]
    exact Clock.measurable_power hu 1 w
  have hs := smoothed_energy x hm
  have he := heat_lint hi hp zero_lt_one x
  have hE : (∫⁻ p, smoothed x g p ^ 2) ≤
      bridgeCost * ENNReal.ofReal (heat 1 g x)^2 := by
    rw [he]
    exact hs
  have h₂ := observed_L2 (fun p => W x p * U p) (smoothed x g) Y τ
    (smoothed_meas x hm) h
  have h₃ := h₂.trans (mul_le_mul_right (add_le_add hE le_rfl) _)
  have hτ : τ ≤ 1 := (cap_le α 0 (pole 1 x γ u) n w).trans (cutoff_le n)
  rw [budget_eq ha₀,clock_pole hu ha₀.le hg,← ENNReal.ofReal_rpow_of_nonneg
    (heat_nonneg_start hp zero_lt_one x) (mul_nonneg ha₀.le hg)]
  exact unit_holder ha' hj (mul_lt_of_lt_one_right ha₀ hg') τ hτ x U hmU h₃

theorem path_domination {M Y : Conv.Space} (n : ℕ)
    (hi : Integrable g) (hp : 0 ≤ᵐ[volume] g)
    (hm : ∀ᵐ p ∂Clock.spaceTime 1, (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 g p.2 + M p)
    (he : ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (capTime α γ x u n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * M p = Y p) :
    ∀ᵐ p ∂Clock.spaceTime (capTime α γ x u n w),
      W x p * (u p.1.toNNReal w p.2 : ℝ≥0∞) ≤ smoothed x g p + ‖Y p‖ₑ := by
  let τ := capTime α γ x u n w
  have hτ : τ ≤ 1 := (cap_le α 0 (pole 1 x γ u) n w).trans (cutoff_le n)
  have hμ : Clock.spaceTime τ ≤ Clock.spaceTime 1 :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hτ)) le_rfl) le_rfl
  have hl : Clock.spaceTime τ ≤ volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have ht : ∀ᵐ p ∂Clock.spaceTime τ, p.1 ∈ Ioc (0:ℝ) (τ:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,ae_mono hμ hm,ae_mono hl he] with p hv hc hd
  rw [smoothed_eq hi hp x p hv.1, W, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
    ← ENNReal.ofReal_mul (heatKernel_nonneg _ _), ← ENNReal.ofReal_add
      (mul_nonneg (heatKernel_nonneg _ _) (heat_nonneg_start hp hv.1 _)) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_left hc (heatKernel_nonneg (1-p.1) (x-p.2))
  rw [mul_add,hd hv] at hh
  exact hh.trans (add_le_add le_rfl (le_abs_self _))

section Close
variable {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {M : ℝ≥0 → Ω → Conv.Space} {G : Ω → ℝ → ℝ} {a : Index}
    {D : MarkedPRM a P F} {S : Set Point} {Z : WhiteNoise P F}

def unitConst (a γ : ℝ) (K : ℝ≥0∞) :=
  stopConst γ (obsCost a (a*γ)) K (inputConst a)

theorem unitConst_fin (ha : 1 < α) (ha' : α ≤ 2) (hj : 1 ≤ α*γ)
    (hg : 0 ≤ γ) (hg' : γ < 1) {K : ℝ≥0∞} (hk : K ≠ ∞) :
    unitConst α γ K ≠ ∞ := by
  have h := zero_lt_one.trans ha
  exact stopConst_finite (obsCost_fin ha' hj (mul_lt_of_lt_one_right h hg')) hk
    (inputConst_finite h) hg hg'

theorem budget_to_max (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < α) (ha' : α ≤ 2) (hj : 1 ≤ α*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p)
    (n : ℕ) {Y : ℝ≥0 → Ω → Conv.Space} (hz : ∀ᵐ w ∂P, ∀ s ≤ (0:ℝ≥0), Y s w = 0)
    (he : ∀ᵐ w ∂P, ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (capTime α γ x u n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * (M 1 w) p = (Y 1 w) p) :
    ∀ᵐ w ∂P, budget α 0 (pole 1 x γ u) n w ≤ obsCost α (α*γ) *
      (maximum 0 1 Y w ^ (α*γ) + startPower α γ x G w) := by
  filter_upwards [hi,hm,he,supPower_eq 1 (q := 1) le_rfl hz] with w h₀ h₁ h₂ h₃
  -- A measurable spatial representative suffices separately on every path.
  obtain ⟨v,hv,hev⟩ := h₀.1.aestronglyMeasurable.aemeasurable
  have hiv := h₀.1.congr hev
  have hpv : 0 ≤ᵐ[volume] v := h₀.2.trans hev.le
  have heq (s : ℝ) (hs : 0 < s) (z : ℝ) : heat s (G w) z = heat s v z := by
    simp only [heat,ite_eq_right hs.ne']
    apply integral_congr_ae
    filter_upwards [hev] with y hy
    rw [hy]
  have ht : ∀ᵐ p ∂Clock.spaceTime 1, p.1 ∈ Ioc (0:ℝ) (↑(1:ℝ≥0) : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hv' : ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 v p.2 + (M 1 w) p := by
    filter_upwards [h₁,ht] with p hh ht'
    rw [← heq _ ht'.1]
    exact hh
  have hd := path_domination (u := u) (M := M 1 w) (Y := Y 1 w) (w := w)
    (x := x) (α := α) (γ := γ) n hiv hpv hv' h₂
  have hb := path_budget hu ha ha' hj hg hg' hv hiv hpv n hd
  rw [← heq 1 zero_lt_one x] at hb
  have hl := terminal_le Y 1 w
  rw [h₃, ENNReal.rpow_one] at hl
  exact hb.trans (mul_le_mul_right (add_le_add
    (ENNReal.rpow_le_rpow hl (zero_le_one.trans hj)) le_rfl) _)

theorem unit_clock_white_raw (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ 2*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    {hc : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 γ u) w ≠ ∞}
    (j : Walsh Z Conv.basis (Conv.integrand_pred hu 1 γ) hc M)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p)
    (x : ℝ) :
    P⁻[poleClock 2 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      unitConst 2 γ (gaussianConstant (2*γ)) *
        P⁻[fun z => 1 + startPower 2 γ x G z | F 0] w := by
  obtain ⟨Y,hY⟩ := white_output Z hu γ x
  have ht : (0:ℝ) < 2 := by norm_num
  exact close_white_budget (H := unitInput 2 γ x u) (Y := Y)
    (B := startPower 2 γ x G) hu hj hg hg' hf
    (obsCost_fin le_rfl hj (mul_lt_of_lt_one_right ht hg')) (inputConst_finite ht)
    (h := unitInput_pred hu 2 γ x) (hc := fun n => ae_of_all P (unitInput_finite ht γ x u n))
    hY (fun n => budget_to_max (x := x) (M := M) (Y := Y n) hu (by norm_num) le_rfl hj hg hg' hi hm n
      (hY n).zero (white_before_cap hu j (hY n)))
    (fun n => ae_of_all P (unitInput_clock ht γ x u n))

theorem unit_clock_jump_raw (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ a.val*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    (hS : MeasurableSet S) (j : Jump Conv.basis D (Conv.integrand 1 γ u) 0 1 S M)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p)
    (x : ℝ) :
    P⁻[poleClock a.val 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      unitConst a.val γ (poissonConstant a (a.val*γ)) *
        P⁻[fun z => 1 + startPower a.val γ x G z | F 0] w := by
  have ha := zero_lt_one.trans a.property.1
  have hclock : ∀ᵐ w ∂P, clock a.val 0 1 (Conv.integrand 1 γ u) w ≠ ∞ := by
    filter_upwards [hf] with w hw using Conv.integrand_clock hu ha hw
  obtain ⟨Y,hY⟩ := jump_output D hS hu γ x
  exact close_jump_budget (H := unitInput a.val γ x u) (Y := Y)
    (B := startPower a.val γ x G) hu hj hg hg' hf
    (obsCost_fin a.property.2.le hj (mul_lt_of_lt_one_right ha hg')) (inputConst_finite ha)
    (unitInput_pred hu a.val γ x) hS hY
    (fun n => budget_to_max (x := x) (M := M) (Y := Y n) hu a.property.1 a.property.2.le hj hg hg' hi hm n
      (hY n).zero (jump_before_cap hu hclock hS j (hY n)))
    (fun n => ae_of_all P (unitInput_clock ha γ x u n))

theorem unit_clock_white (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ 2*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (_h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry G))
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    {hc : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 γ u) w ≠ ∞}
    (j : Walsh Z Conv.basis (Conv.integrand_pred hu 1 γ) hc M)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p)
    (x : ℝ) :
    P⁻[poleClock 2 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      unitConst 2 γ (gaussianConstant (2*γ)) *
        P⁻[fun z => 1 + startPower 2 γ x G z | F 0] w :=
  unit_clock_white_raw hu hj hg hg' hi hf j hm x

theorem unit_clock_jump (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ a.val*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (_h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry G))
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    (hS : MeasurableSet S) (j : Jump Conv.basis D (Conv.integrand 1 γ u) 0 1 S M)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p)
    (x : ℝ) :
    P⁻[poleClock a.val 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      unitConst a.val γ (poissonConstant a (a.val*γ)) *
        P⁻[fun z => 1 + startPower a.val γ x G z | F 0] w :=
  unit_clock_jump_raw hu hj hg hg' hi hf hS j hm x

end Close
end Group13.Absorbing

#check Group13.Absorbing.unit_clock_white
#check Group13.Absorbing.unit_clock_jump
#print axioms Group13.Absorbing.power_bound
#print axioms Group13.Absorbing.smoothed_energy
#print axioms Group13.Absorbing.path_budget
#print axioms Group13.Absorbing.budget_to_max
#print axioms Group13.Absorbing.unit_clock_white
#print axioms Group13.Absorbing.unit_clock_jump
