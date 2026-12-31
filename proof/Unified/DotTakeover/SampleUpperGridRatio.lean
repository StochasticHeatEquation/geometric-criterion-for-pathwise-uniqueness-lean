import Unified.DotTakeover.SampleUpperRate
import Unified.Local16.HitSamplingConvention14
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (bigL tau L_pos tau_pos tau_le_u)
open SHEG14.FirstHit (meshSize samplingUnit samplingTau samplingEta samplingDelta samplingCount)

theorem grid_denominator_log {u a b : ℝ} (hu : 0<u) (hu' : u≤1) (ha : 1≤a) (hb : 0≤b)
    {J : ℕ} (hJ : 0<J) (hfloor : J=⌊tau u/((u^b)^(1/a))⌋₊) :
    tau u*(u^b)^(1-1/a)/2 ≤ (J:ℝ)*u^b ∧
    1+Real.log J ≤ (1+b/a)*bigL u := by
  let η := u^b
  let Δ := η^(1/a)
  have hη : 0<η := Real.rpow_pos_of_pos hu _
  have hΔ : 0<Δ := Real.rpow_pos_of_pos hη _
  have hτ := tau_pos hu
  have hratio : 0≤tau u/Δ := div_nonneg hτ.le hΔ.le
  have hJreal : 1≤(J:ℝ) := by exact_mod_cast hJ
  have hfloor' : J=⌊tau u/Δ⌋₊ := hfloor
  have hl : (J:ℝ) ≤ tau u/Δ := hfloor' ▸ Nat.floor_le hratio
  have hu1 : tau u/Δ < (J:ℝ)+1 := by rw [hfloor']; exact Nat.lt_floor_add_one _
  have hTwo : tau u/Δ≤2*J := hu1.le.trans (by linarith)
  have hD : tau u*(u^b)^(1-1/a) = tau u/Δ*η := by
    dsimp [Δ,η]
    rw [Real.rpow_sub (Real.rpow_pos_of_pos hu _),Real.rpow_one]
    ring
  constructor
  · rw [hD]
    nlinarith only [mul_le_mul_of_nonneg_right hTwo hη.le]
  · have hΔ' : Δ=u^(b/a) := by dsimp [Δ,η]; rw [← Real.rpow_mul hu.le]; congr 1; ring
    have hlt : (J:ℝ) ≤ 1/Δ := hl.trans (div_le_div_of_nonneg_right ((tau_le_u hu.le).trans hu') hΔ.le)
    have hlog := Real.log_le_log (by linarith) hlt
    rw [one_div,Real.log_inv,hΔ',Real.log_rpow hu] at hlog
    have hlogu : Real.log u≤0 := Real.log_nonpos hu.le hu'
    unfold bigL
    rw [abs_of_nonpos hlogu]
    nlinarith [div_nonneg hb (by linarith : 0≤a),mul_nonneg (div_nonneg hb (by linarith : 0≤a)) (neg_nonneg.mpr hlogu)]

theorem samplingUnit_tendsto (D0 : ℝ≥0) :
    Tendsto (fun i => (samplingUnit i D0:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (1/2:ℝ)^i) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : (fun i => (samplingUnit i D0:ℝ)) = fun i => (1/2:ℝ)^i/(D0:ℝ) := by
    funext i
    unfold samplingUnit meshSize
    push_cast
    rw [div_pow,one_pow,one_div]
  rw [he]
  simpa using h.div_const (D0:ℝ)

theorem eventual_grid_positive {D0 : ℝ≥0} (hD : 4≤D0) {a b : ℝ} (ha : 1≤a) (hb : a<b) :
    ∀ᶠ i in atTop, 0<samplingCount (samplingUnit i D0) b a := by
  let u := fun i => (samplingUnit i D0:ℝ)
  have hu : Tendsto u atTop (𝓝 0) := samplingUnit_tendsto D0
  have hp : ∀ᶠ i in atTop, 0<u i := Eventually.of_forall fun i => NNReal.coe_pos.mpr (SHEG14.FirstHit.samplingUnit_pos i hD)
  have hba : 0<b/a-1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by linarith : 0<a)).mpr (by simpa using hb)
  have h := log_power_tendsto hu hp hba (show 0<(2:ℝ) by norm_num)
  have hsmall : ∀ᶠ i in atTop, (u i)^(b/a-1)*bigL (u i)^(2:ℝ) < 1 := h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hsmall,hp] with i hi hpos
  let Δ := samplingDelta (samplingUnit i D0) b a
  have hΔ : (Δ:ℝ)= (u i)^(b/a) := by
    unfold Δ samplingDelta samplingEta u
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (Real.rpow_nonneg (samplingUnit i D0).coe_nonneg _) _),← Real.rpow_mul (samplingUnit i D0).coe_nonneg]
    congr 1
    ring
  have hΔp : 0<(Δ:ℝ) := hΔ.symm ▸ Real.rpow_pos_of_pos hpos _
  have hratio : (Δ:ℝ)/tau (u i) = (u i)^(b/a-1)*bigL (u i)^(2:ℝ) := by
    rw [hΔ,tau]
    calc
      _ = ((u i)^(b/a)/(u i))*(bigL (u i))^2 := by field_simp <;> ring
      _ = ((u i)^(b/a)/(u i)^(1:ℝ))*(bigL (u i))^(2:ℝ) := by rw [Real.rpow_one,Real.rpow_two]
      _ = _ := by rw [← Real.rpow_sub hpos]
  rw [← hratio] at hi
  unfold samplingCount
  apply Nat.floor_pos.mpr
  rw [SHEG14.FirstHit.samplingTau_eq]
  change 1≤tau (u i)/(Δ:ℝ)
  apply (le_div_iff₀ hΔp).mpr
  simpa only [one_mul] using ((div_lt_iff₀ (tau_pos hpos)).mp hi).le

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.grid_denominator_log
#print axioms Unified.DotTakeover.SampleUpper.eventual_grid_positive

