import Mathlib
import Unified.Theory02.Actual
import Unified.Theory07.Weights

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace CertOrdinary
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {z g f : ℝ → ℝ}
  {Q B r H G Z C V K : ℝ}

/-- All equalities are with respect to one probability law. -/
structure Moments (μ : Measure ℝ) (z g f : ℝ → ℝ) (Q B r H G Z C V : ℝ) : Prop where
  iQ : Integrable (fun t => z t ^ 2 / g t) μ
  mQ : (∫ t, z t ^ 2 / g t ∂μ) = Q
  iB : Integrable (fun t => z t ^ 2) μ
  mB : (∫ t, z t ^ 2 ∂μ) = B
  ir : Integrable (fun t => z t) μ
  mr : (∫ t, z t ∂μ) = r
  iH : Integrable (fun t => z t * g t) μ
  mH : (∫ t, z t * g t ∂μ) = H
  iG : Integrable (fun t => g t) μ
  mG : (∫ t, g t ∂μ) = G
  iZ : Integrable (fun t => g t * (1-g t)) μ
  mZ : (∫ t, g t * (1-g t) ∂μ) = Z
  iC : Integrable (fun t => f t) μ
  mC : (∫ t, f t ∂μ) = C
  iV : Integrable (fun t => z t * f t) μ
  mV : (∫ t, z t * f t ∂μ) = V

theorem integrate_row (m : Moments μ z g f Q B r H G Z C V)
    (s a b c d e h i j : ℝ)
    (pos : ∀ᵐ t ∂μ, 0 ≤ s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t) + d * (z t * g t) + e * (g t) + h * (g t * (1-g t)) + i * (f t) + j * (z t * f t)) :
    0 ≤ s + a * (Q) + b * (B) + c * (r) + d * (H) + e * (G) + h * (Z) + i * (C) + j * (V) := by
  have h0 : Integrable (fun _ : ℝ => s) μ := integrable_const _
  have h1 : Integrable (fun t => s + a * (z t ^ 2 / g t)) μ := h0.add (m.iQ.const_mul a)
  have h2 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2)) μ := h1.add (m.iB.const_mul b)
  have h3 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t)) μ := h2.add (m.ir.const_mul c)
  have h4 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t) + d * (z t * g t)) μ := h3.add (m.iH.const_mul d)
  have h5 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t) + d * (z t * g t) + e * (g t)) μ := h4.add (m.iG.const_mul e)
  have h6 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t) + d * (z t * g t) + e * (g t) + h * (g t * (1-g t))) μ := h5.add (m.iZ.const_mul h)
  have h7 : Integrable (fun t => s + a * (z t ^ 2 / g t) + b * (z t ^ 2) + c * (z t) + d * (z t * g t) + e * (g t) + h * (g t * (1-g t)) + i * (f t)) μ := h6.add (m.iC.const_mul i)
  have hp := integral_nonneg_of_ae pos
  rw [integral_add h7 (m.iV.const_mul j), integral_const_mul, m.mV] at hp
  rw [integral_add h6 (m.iC.const_mul i), integral_const_mul, m.mC] at hp
  rw [integral_add h5 (m.iZ.const_mul h), integral_const_mul, m.mZ] at hp
  rw [integral_add h4 (m.iG.const_mul e), integral_const_mul, m.mG] at hp
  rw [integral_add h3 (m.iH.const_mul d), integral_const_mul, m.mH] at hp
  rw [integral_add h2 (m.ir.const_mul c), integral_const_mul, m.mr] at hp
  rw [integral_add h1 (m.iB.const_mul b), integral_const_mul, m.mB] at hp
  rw [integral_add h0 (m.iQ.const_mul a), integral_const_mul, m.mQ] at hp
  simpa only [integral_const,probReal_univ,one_smul] using hp

/-- The mixed second moment estimate follows from the reproducing feature,
    with no division by C or 1-C. -/
theorem mixed_feature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w k : E) {a b : ℝ} (hu : ‖u‖^2 = K) (hw : ‖w‖^2 = C) (hk : ‖k‖^2 = 1)
    (huw : ⟪u,w⟫_ℝ = G) (huk : ⟪u,k⟫_ℝ = a) (hwk : ⟪w,k⟫_ℝ = b)
    (x y : ℝ) :
    (x*(a-G)+y*(b-C))^2 ≤ (x^2*K+2*x*y*G+y^2*C)*(1-2*b+C) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x • u + y • w) (k-w)) 2
  rw [sq_abs,mul_pow,norm_sub_sq_real,hk,hw,real_inner_comm w k,hwk,
    ← real_inner_self_eq_norm_sq (x • u + y • w)] at hh
  simp only [inner_add_left,inner_add_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hu,hw,huk,hwk,
    real_inner_comm u w,huw] at hh
  linarith only [hh]

theorem five_squares (m : Moments μ z g f Q B r H G Z C V)
    (hg : ∀ᵐ t ∂μ, 0 < g t ∧ g t ≤ 1)
    (hc : 0 ≤ C) (hf : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ √C)
    (mix : ∀ x y : ℝ, ∀ᵐ t ∂μ,
      (x*(g t-G)+y*(f t-C))^2 ≤ (x^2*K+2*x*y*G+y^2*C)*(1-2*f t+C))
    (x y a : ℝ) :
    Q ≥ 2*x*r + 2*y*H - x^2*G - 2*x*y*(G-Z) -
      y^2*((1+2*a)*(G-Z)-(2*a+a^2)*G+a^2) ∧
    Q ≥ B + 2*x*(r-H) - x^2*Z ∧
    B-r^2 ≥ 2*x*(H-r*G)-x^2*(G-Z-G^2) ∧
    B-r^2 ≥ -2*y*(r*C-V)-y^2*(C^(3/2:ℝ)-C^2) ∧
    B-r^2 ≥ 2*x*(H-r*G)-2*y*(r*C-V)-x^2*(K*(1-C)+G^2)-2*x*y*G-y^2*C := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := integrate_row m (y^2*a^2) 1 0 (-2*x) (-2*y)
      (x^2+2*x*y+y^2*(1-a^2)) (-2*x*y-y^2*(1+2*a)) 0 0 (by
        filter_upwards [hg] with t ht
        have he := div_nonneg (sq_nonneg (z t-g t*(x+y*g t))) ht.1.le
        have hd := mul_nonneg (sq_nonneg (y*(g t-a))) (sub_nonneg.mpr ht.2)
        refine (add_nonneg he hd).trans_eq ?_
        field_simp [ht.1.ne']
        <;> ring)
    linarith only [h]
  · have h := integrate_row m 0 1 (-1) (-2*x) (2*x) 0 (x^2) 0 0 (by
      filter_upwards [hg] with t ht
      refine (div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
        (sq_nonneg (z t-x*g t))) ht.1.le).trans_eq ?_
      field_simp [ht.1.ne']
      <;> ring)
    linarith only [h]
  · have h := integrate_row m ((r-x*G)^2) 0 1 (-2*(r-x*G)) (-2*x)
      (2*x*(r-x*G)+x^2) (-x^2) 0 0 (by
        filter_upwards with t
        exact (sq_nonneg (z t-r-x*(g t-G))).trans_eq (by ring))
    linarith only [h]
  · have hp : C^(3/2:ℝ) = C * √C := by
      rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.rpow_add_of_nonneg hc
        (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
    rw [hp]
    have h := integrate_row m ((r-y*C)^2) 0 1 (-2*(r-y*C)) 0 0 0
      (2*y*(r-y*C)+y^2*√C) (-2*y) (by
        filter_upwards [hf] with t ht
        have hd := mul_nonneg (sq_nonneg y) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
        exact (add_nonneg (sq_nonneg (z t-r-y*(f t-C))) hd).trans_eq (by ring))
    linarith only [h]
  · let D := x^2*K+2*x*y*G+y^2*C
    have h := integrate_row m (r^2-2*r*(x*G+y*C)+D*(1+C)) 0 1
      (-2*r+2*(x*G+y*C)) (-2*x) (2*r*x) 0 (2*r*y-2*D) (-2*y) (by
        filter_upwards [mix x y] with t ht
        refine (add_nonneg (sq_nonneg (z t-r-(x*(g t-G)+y*(f t-C))))
          (sub_nonneg.mpr ht)).trans_eq ?_
        unfold D
        ring)
    unfold D at h
    linarith only [h, sq_nonneg (x*G+y*C)]

/-- Specialize all five inequalities to the original Gaussian tilt,
    conditional on moment identification and the reproducing vectors. -/
theorem tilt_squares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℝ → ℝ} {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) (1/2))
    (m : Moments μ (Unified.Theory07.zeta Unified.Theory07.phiZero β n)
      Unified.Theory07.gauss f Q B r H G Z C V)
    (u w : E) (k : ℝ → E) (hu : ‖u‖^2 = K) (hw : ‖w‖^2 = C)
    (huw : ⟪u,w⟫_ℝ = G) (hk : ∀ t, ‖k t‖^2 = 1)
    (huk : ∀ t, ⟪u,k t⟫_ℝ = Unified.Theory07.gauss t)
    (hwk : ∀ t, ⟪w,k t⟫_ℝ = f t) (hn : ∀ᵐ t ∂μ, 0 ≤ f t)
    (x y a : ℝ) :
    Q ≥ 2*x*r + 2*y*H - x^2*G - 2*x*y*(G-Z) -
      y^2*((1+2*a)*(G-Z)-(2*a+a^2)*G+a^2) ∧
    Q ≥ B + 2*x*(r-H) - x^2*Z ∧
    B-r^2 ≥ 2*x*(H-r*G)-x^2*(G-Z-G^2) ∧
    B-r^2 ≥ -2*y*(r*C-V)-y^2*(C^(3/2:ℝ)-C^2) ∧
    B-r^2 ≥ 2*x*(H-r*G)-2*y*(r*C-V)-x^2*(K*(1-C)+G^2)-2*x*y*G-y^2*C := by
  have hc : 0 ≤ C := (sq_nonneg ‖w‖).trans_eq hw
  refine five_squares m (Filter.Eventually.of_forall Unified.Theory07.gauss_bounds) hc
    ?_ ?_ x y a
  · filter_upwards [hn] with t ht
    refine ⟨ht, ?_⟩
    have he : ‖k t‖ = 1 := by nlinarith [hk t, norm_nonneg (k t)]
    have h := abs_real_inner_le_norm w (k t)
    rw [hwk,he,mul_one] at h
    rw [← hw, Real.sqrt_sq (norm_nonneg w)]
    exact (le_abs_self _).trans h
  · intro X Y
    exact Filter.Eventually.of_forall fun t =>
      mixed_feature u w (k t) hu hw (hk t) huw (huk t) (hwk t) X Y

open Unified.Theory02
open Unified.Theory07 (zeta gauss phiZero phiZero_pos gauss_bounds zeta_bound)

theorem tilt_ratio {n : ℝ → ℝ} {β t : ℝ} (hn : 0 ≤ n t)
    (hb : β ∈ Set.Icc (0:ℝ) (1/2)) :
    (zeta phiZero β n t)^2 / gauss t ≤ 1 + n t / phiZero := by
  obtain ⟨hg,hu⟩ := gauss_bounds t
  have hn' := div_nonneg hn phiZero_pos.le
  have he : (zeta phiZero β n t)^2 / gauss t =
      (gauss t)^(1-2*β) * (n t / phiZero)^(2*β) := by
    unfold zeta
    rw [mul_pow, ← Real.rpow_mul_natCast hg.le, ← Real.rpow_mul_natCast hn']
    push_cast
    rw [div_eq_iff hg.ne',show (1-β)*2 = (1-2*β)+1 by ring,
      Real.rpow_add hg,Real.rpow_one,show β*2 = 2*β by ring]
    ring
  rw [he]
  have hp := Real.rpow_le_one hg.le hu (show 0 ≤ 1-2*β by linarith [hb.2])
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hn' _) hp).trans ?_
  rcases le_total (n t / phiZero) 1 with h | h
  · exact (Real.rpow_le_one hn' h (by linarith [hb.1])).trans (le_add_of_nonneg_right hn')
  · have hi := Real.rpow_le_rpow_of_exponent_le h (show 2*β ≤ 1 by linarith [hb.2])
    rw [Real.rpow_one] at hi
    exact hi.trans (le_add_of_nonneg_left zero_le_one)

def potential (l : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ s, exp (-l * |t-s|) ∂μ

theorem law_squares {l β : ℝ} (hl : 0 < l) (hb : β ∈ Set.Icc (0:ℝ) (1/2))
    {n : ℝ → ℝ} (hn : Integrable n μ) (hn0 : ∀ᵐ t ∂μ, 0 ≤ n t)
    (x y a : ℝ) :
    let z := zeta phiZero β n
    let Q := ∫ t, z t ^ 2 / gauss t ∂μ
    let B := ∫ t, z t ^ 2 ∂μ
    let r := ∫ t, z t ∂μ
    let H := ∫ t, z t * gauss t ∂μ
    let G := ∫ t, gauss t ∂μ
    let Z := ∫ t, gauss t * (1-gauss t) ∂μ
    let C := energy l μ
    let V := ∫ t, z t * potential l μ t ∂μ
    let K := (kernel l).xx
    Q ≥ 2*x*r + 2*y*H - x^2*G - 2*x*y*(G-Z) -
      y^2*((1+2*a)*(G-Z)-(2*a+a^2)*G+a^2) ∧
    Q ≥ B + 2*x*(r-H) - x^2*Z ∧
    B-r^2 ≥ 2*x*(H-r*G)-x^2*(G-Z-G^2) ∧
    B-r^2 ≥ -2*y*(r*C-V)-y^2*(C^(3/2:ℝ)-C^2) ∧
    B-r^2 ≥ 2*x*(H-r*G)-2*y*(r*C-V)-x^2*(K*(1-C)+G^2)-2*x*y*G-y^2*C := by
  intro z Q B r H G Z C V K
  let w := ∫ t, feature hl t ∂μ
  have hi : Integrable (feature hl) μ := kernel_integrable (feature_inner hl)
  have hu (t : ℝ) : ⟪first.vec l,feature hl t⟫_ℝ = gauss t := by
    rw [reproduce hl t first]
    change test 0 t = gauss t
    simp [test,gauss]
  have hw (t : ℝ) : ⟪w,feature hl t⟫_ℝ = potential l μ t := by
    rw [real_inner_comm (feature hl t) w]
    unfold w potential
    rw [average hi]
    simp only [feature_inner]
  have hp (t : ℝ) : 0 ≤ potential l μ t ∧ potential l μ t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (exp_pos _).le), ?_⟩
    change (∫ s, exp (-l * |t-s|) ∂μ) ≤ 1
    have hi' : Integrable (fun s => exp (-l * |t-s|)) μ := by
      refine (integrable_const (1:ℝ)).mono' (show Continuous (fun s => exp (-l * |t-s|)) by fun_prop).aestronglyMeasurable ?_
      filter_upwards with s
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (abs_nonneg _))
    have ha := integral_mono hi' (integrable_const (1:ℝ)) (fun s =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (abs_nonneg (t-s))))
    simpa using ha
  have hg : Continuous gauss := by unfold gauss; fun_prop
  have hf : Continuous (potential l μ) := by
    rw [show potential l μ = fun t => ⟪w,feature hl t⟫_ℝ from funext fun t => (hw t).symm]
    exact continuous_const.inner (kernel_continuous (feature_inner hl))
  have hz : AEMeasurable z μ :=
    (hg.measurable.aemeasurable.pow_const (1-β)).mul
      ((hn.aemeasurable.div_const phiZero).pow_const β)
  have base : Integrable (fun t => 1 + n t / phiZero) μ :=
    (integrable_const (1:ℝ)).add (hn.div_const phiZero)
  have bounded (u : ℝ → ℝ) (h : AEMeasurable u μ)
      (hh : ∀ t, 0 ≤ n t → 0 ≤ u t ∧ u t ≤ 1 + n t / phiZero) : Integrable u μ := by
    refine base.mono' h.aestronglyMeasurable ?_
    filter_upwards [hn0] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hh t ht).1]
    exact (hh t ht).2
  have unit (u : ℝ → ℝ) (h : Continuous u) (hh : ∀ t, 0 ≤ u t ∧ u t ≤ 1) :
      Integrable u μ ∧ Integrable (fun t => z t * u t) μ := by
    refine ⟨bounded u h.measurable.aemeasurable (fun t ht => ⟨(hh t).1,
      (hh t).2.trans (le_add_of_nonneg_right (div_nonneg ht phiZero_pos.le))⟩),
      bounded _ (hz.mul h.measurable.aemeasurable) ?_⟩
    intro t ht
    obtain ⟨hz0,hz1,_⟩ := zeta_bound phiZero_pos ht hb.1 hb.2
    exact ⟨mul_nonneg hz0 (hh t).1,(mul_le_of_le_one_right hz0 (hh t).2).trans hz1⟩
  have gu := unit gauss hg (fun t => ⟨(gauss_bounds t).1.le,(gauss_bounds t).2⟩)
  have fu := unit _ hf hp
  have m : Moments μ z gauss (potential l μ) Q B r H G Z C V := by
    refine ⟨bounded _ ((hz.pow_const (2:ℕ)).div hg.measurable.aemeasurable) ?_,rfl,
      bounded _ (hz.pow_const (2:ℕ)) ?_,rfl,bounded _ hz ?_,rfl,gu.2,rfl,gu.1,rfl,
      bounded _ (hg.mul (continuous_const.sub hg)).measurable.aemeasurable ?_,rfl,fu.1,rfl,fu.2,rfl⟩
    · intro t ht
      exact ⟨div_nonneg (sq_nonneg _) (gauss_bounds t).1.le,tilt_ratio ht hb⟩
    · intro t ht
      exact ⟨sq_nonneg _,(zeta_bound phiZero_pos ht hb.1 hb.2).2.2⟩
    · intro t ht
      have hz' := zeta_bound phiZero_pos ht hb.1 hb.2
      exact ⟨hz'.1,hz'.2.1⟩
    · intro t ht
      obtain ⟨hg0,hg1⟩ := gauss_bounds t
      exact ⟨mul_nonneg hg0.le (sub_nonneg.mpr hg1),
        (mul_le_of_le_one_right hg0.le (sub_le_self _ hg0.le)).trans
          (hg1.trans (le_add_of_nonneg_right (div_nonneg ht phiZero_pos.le)))⟩
  refine tilt_squares hb m (first.vec l) w (feature hl) ?_
    (average_norm hi (feature_inner hl)) ?_ ?_ hu hw
    (Filter.Eventually.of_forall fun t => (hp t).1) x y a
  · rw [← real_inner_self_eq_norm_sq]
    exact (actualEntries hl).xx
  · unfold w
    rw [average hi]
    exact integral_congr_ae (Filter.Eventually.of_forall hu)
  · intro t
    rw [← real_inner_self_eq_norm_sq,feature_inner]
    simp

theorem density_squares {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) (1/2))
    {n : ℝ → ℝ} (hn : Unified.Theory07.Density n)
    (x y a : ℝ) :
    let μ : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (n t))
    let l : ℝ := 119 / 100
    let z := zeta phiZero β n
    let Q := ∫ t, z t ^ 2 / gauss t ∂μ
    let B := ∫ t, z t ^ 2 ∂μ
    let r := ∫ t, z t ∂μ
    let H := ∫ t, z t * gauss t ∂μ
    let G := ∫ t, gauss t ∂μ
    let Z := ∫ t, gauss t * (1-gauss t) ∂μ
    let C := energy l μ
    let V := ∫ t, z t * potential l μ t ∂μ
    let K := (kernel l).xx
    Q ≥ 2*x*r + 2*y*H - x^2*G - 2*x*y*(G-Z) -
      y^2*((1+2*a)*(G-Z)-(2*a+a^2)*G+a^2) ∧
    Q ≥ B + 2*x*(r-H) - x^2*Z ∧
    B-r^2 ≥ 2*x*(H-r*G)-x^2*(G-Z-G^2) ∧
    B-r^2 ≥ -2*y*(r*C-V)-y^2*(C^(3/2:ℝ)-C^2) ∧
    B-r^2 ≥ 2*x*(H-r*G)-2*y*(r*C-V)-x^2*(K*(1-C)+G^2)-2*x*y*G-y^2*C := by
  intro ν l
  haveI : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hn.integrable hn.nonneg,hn.mass,ENNReal.ofReal_one]
  have hi : Integrable n ν := by
    unfold ν
    apply (integrable_withDensity_iff_integrable_smul₀'
      hn.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply hn.square.congr
    filter_upwards [hn.nonneg] with t ht
    rw [ENNReal.toReal_ofReal ht,smul_eq_mul]
  have h0 : ∀ᵐ t ∂ν, 0 ≤ n t :=
    hn.nonneg.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  exact law_squares (l := l) (by norm_num [l]) hb hi h0 x y a

end CertOrdinary

#check CertOrdinary.integrate_row
#print axioms CertOrdinary.integrate_row

#check CertOrdinary.mixed_feature
#print axioms CertOrdinary.mixed_feature

#check CertOrdinary.five_squares
#print axioms CertOrdinary.five_squares

#check CertOrdinary.tilt_squares
#print axioms CertOrdinary.tilt_squares

#check CertOrdinary.tilt_ratio
#print axioms CertOrdinary.tilt_ratio

#check CertOrdinary.law_squares
#print axioms CertOrdinary.law_squares

#check CertOrdinary.density_squares
#print axioms CertOrdinary.density_squares
