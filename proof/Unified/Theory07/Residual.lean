import Unified.Theory07.Center

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s M t : ℝ} {h g : ℝ → ℝ}

/-- The positive part at the supremum need not have unit mass. -/
structure Trial (s : ℝ) (g : ℝ → ℝ) : Prop where
  integrable : Integrable g
  nonneg : ∀ x, 0 ≤ g x
  cap : ∀ x, s * g x ≤ 1

theorem profile_trial (hl : 0 < ℓ) (hs : 0 < s) (hp : 0 < M) (hh : Density h) :
    Trial s (profile ℓ s M h) ∧ (∫ x, profile ℓ s M h x) ≤ (2/ℓ)/s := by
  obtain ⟨hi,he⟩ := potential_total hl hh
  have hn (x : ℝ) : 0 ≤ profile ℓ s M h x := div_nonneg (le_max_right _ _) hs.le
  have hub (x : ℝ) : profile ℓ s M h x ≤ potential ℓ h x / s :=
    div_le_div_of_nonneg_right (max_le (sub_le_self _ hp.le) (potential_bounds hl hh x).1) hs.le
  have hg : Integrable (profile ℓ s M h) := by
    refine (hi.div_const s).mono' (profile_continuous hl hh s M).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hub x
  refine ⟨⟨hg,hn,fun x => ?_⟩,?_⟩
  · rw [mul_comm]
    exact ((le_div_iff₀ hs).mp (hub x)).trans (potential_bounds hl hh x).2
  · rw [← he, ← integral_div]
    exact integral_mono hg (hi.div_const _) hub

theorem Trial.square (hg : Trial s g) (hs : 0 < s) : Integrable (fun x => g x * g x) := by
  refine hg.integrable.bdd_mul hg.integrable.aestronglyMeasurable (c := 1/s) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x), le_div_iff₀ hs, mul_comm]
  exact hg.cap x

theorem Trial.lower (hg : Trial s g) (hs : 0 < s) (hl : 0 < ℓ) (hG : 0 < ∫ x, g x) :
    -(∫ x, g x) ≤ energy ℓ s g := by
  have hd := normalize_density (Eventually.of_forall hg.nonneg) hg.integrable
    ((memLp_two_iff_integrable_sq hg.integrable.aestronglyMeasurable).mpr
      (by simpa only [pow_two] using hg.square hs)) hG
  have hn : 0 ≤ ∫ x, g x * potential ℓ g x := by
    refine integral_nonneg fun x => mul_nonneg (hg.nonneg x) ?_
    have h0 := (potential_bounds hl hd x).1
    rw [potential_scale] at h0
    exact nonneg_of_mul_nonneg_right h0 (inv_pos.mpr hG)
  have hu : s * (∫ x, g x * g x) ≤ ∫ x, g x := by
    rw [← integral_const_mul]
    apply integral_mono ((hg.square hs).const_mul _) hg.integrable
    intro x
    dsimp only
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hg.nonneg x) (hg.cap x)
  unfold energy
  linarith

theorem pair_scale (ℓ s a : ℝ) (h g : ℝ → ℝ) :
    pair ℓ s h (fun x => a * g x) = a * pair ℓ s h g := by
  unfold pair
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem quadratic_test (hl : 0 < ℓ) (hs : 0 < s)
    (hub : ∀ k, Density k → energy ℓ s k ≤ M)
    (hh : Density h) (hg : Trial s g) (ht : 0 < t) :
    energy ℓ s h + 2*t*pair ℓ s h g - t^2*(∫ x, g x) ≤ M*(1+t*(∫ x, g x))^2 := by
  let G := ∫ x, g x
  rcases (show 0 ≤ G from integral_nonneg hg.nonneg).eq_or_lt with hz|hG
  · have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg.nonneg)
      hg.integrable).mp hz.symm
    have hzero : pair ℓ s h g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [show g x = 0 from hx]
    change energy ℓ s h + 2*t*pair ℓ s h g - t^2*G ≤ M*(1+t*G)^2
    simpa only [hzero,← hz,mul_zero,add_zero,sub_zero,one_pow,mul_one] using hub h hh
  have hd := normalize_density (Eventually.of_forall hg.nonneg) hg.integrable
    ((memLp_two_iff_integrable_sq hg.integrable.aestronglyMeasurable).mpr
      (by simpa only [pow_two] using hg.square hs)) hG
  let u := t*G/(1+t*G)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by positivity) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 1+t*G)).mpr (by linarith)⟩
  have hv := hub _ (hh.mix_valid hd hu)
  rw [energy_mix hl s hh hd hu, pair_scale, energy_scale] at hv
  have eq : energy ℓ s h + 2*t*pair ℓ s h g + t^2*energy ℓ s g ≤ M*(1+t*G)^2 := by
    unfold u at hv
    apply (div_le_iff₀ (by positivity : 0 < (1+t*G)^2)).mp
    convert hv using 1
    unfold G at hG ⊢
    field_simp
    ring
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left (hg.lower hs hl hG) (sq_nonneg t)] :
    energy ℓ s h + 2*t*pair ℓ s h g - t^2*(∫ x, g x) ≤
      energy ℓ s h + 2*t*pair ℓ s h g + t^2*energy ℓ s g) eq

theorem square_gap_integrable (hs : 0 < s) (hh : Density h) (hg : Trial s g) :
    Integrable (fun x => (g x - h x)^2) := by
  have h₁ := (memLp_two_iff_integrable_sq hg.integrable.aestronglyMeasurable).mpr
    (by simpa only [pow_two] using hg.square hs)
  have h₂ := (memLp_two_iff_integrable_sq hh.integrable.aestronglyMeasurable).mpr
    (by simpa only [pow_two] using hh.square)
  exact (memLp_two_iff_integrable_sq (h₁.sub h₂).aestronglyMeasurable).mp (h₁.sub h₂)

theorem gap_bound (hl : 0 < ℓ) (hs : 0 < s) (hh : Density h)
    (hg : Trial s g) (he : g = profile ℓ s M h) :
    s * (∫ x, (g x - h x)^2) ≤ pair ℓ s h g - M*(∫ x, g x) + (M - energy ℓ s h) := by
  have hfg : Integrable (fun x => fieldValue ℓ s h x * g x) := by
    have hm := hg.integrable.bdd_mul (potential_meas ℓ hh)
      (Eventually.of_forall (potential_norm hl hh))
    have hn := hh.integrable.mul_bdd hg.integrable.aestronglyMeasurable (c := 1/s)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x), le_div_iff₀ hs, mul_comm]
        exact hg.cap x)
    simpa only [fieldValue, sub_mul, mul_assoc, Pi.sub_def] using hm.sub (hn.const_mul s)
  rw [← pair_self hl s hh]
  unfold pair
  conv_rhs => rhs; lhs; rw [← mul_one M, ← hh.mass]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hfg (hg.integrable.const_mul M),
    ← integral_sub (hh.integrable.const_mul M) (field_integrable hl s hh hh),
    ← integral_add (f := fun x => fieldValue ℓ s h x * g x - M*g x)
      (g := fun x => M*h x - fieldValue ℓ s h x * h x) (hfg.sub (hg.integrable.const_mul M))
      ((hh.integrable.const_mul M).sub (field_integrable hl s hh hh))]
  refine integral_mono_ae ((square_gap_integrable hs hh hg).const_mul s)
    ((hfg.sub (hg.integrable.const_mul M)).add
      ((hh.integrable.const_mul M).sub (field_integrable hl s hh hh))) ?_
  filter_upwards [hh.nonneg] with x hx
  simp only [fieldValue]
  rcases le_total M (potential ℓ h x) with hm|hm
  · have hsg : s*g x = potential ℓ h x - M := by
      rw [he,profile,max_eq_left (sub_nonneg.mpr hm),mul_div_cancel₀ _ hs.ne']
    nlinarith [congrArg (fun z => z * (g x - h x)) hsg]
  · have hg0 : g x = 0 := by rw [he,profile,max_eq_right (sub_nonpos.mpr hm),zero_div]
    rw [hg0]
    nlinarith [mul_le_mul_of_nonneg_right hm hx]

#print axioms profile_trial
#print axioms Trial.square
#print axioms Trial.lower
#print axioms pair_scale
#print axioms quadratic_test
#print axioms square_gap_integrable
#print axioms gap_bound
#check gap_bound
end Unified.Theory07
