import Unified.Laplace30.Profile
import Unified.Laplace30.Order
import SheTheorem.HeatKernel

/-! Three deterministic or averaging steps for coarse-test-proof. The
drift estimate and the bridge descent are kept separate from these steps. -/

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

variable {K e H R s y : ℝ}

theorem profile_weight (hK : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hH : 32 ≤ H) (hs : 1 ≤ s) (hs' : s ≤ 3) (y : ℝ) :
    V K e R s y ≤ K * Real.sqrt (2 * Real.pi * H) * exp (R^2/H) * heatKernel H y := by
  have hh : 0 < H := by linarith
  have ht : 0 < s := by linarith
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * H) := by positivity
  have hsq : y^2 ≤ 2 * (square R y + R^2) := by
    let d := max (|y| - R) 0
    have hy : |y| ≤ d+R := by unfold d; linarith [le_max_left (|y|-R) (0:ℝ)]
    have ht' := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at ht'
    change y^2 ≤ 2 * (d^2 + R^2)
    nlinarith [sq_nonneg (d-R)]
  have hp : -(square R y)/(4*s) ≤ R^2/H + -(y^2)/(2*H) := by
    have hz : 0 ≤ square R y := sq_nonneg _
    calc
      _ ≤ -(square R y)/H := by
        rw [div_le_div_iff₀ (by positivity) hh]
        nlinarith [mul_le_mul_of_nonneg_left (show 4*s ≤ H by linarith) hz]
      _ ≤ _ := by field_simp <;> linarith
  have hpow : s^(-e) ≤ 1 := by
    rw [Real.rpow_neg ht.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hs he.le)
  unfold V
  calc
    _ ≤ K * exp (R^2/H + -(y^2)/(2*H)) := mul_le_mul
      (mul_le_of_le_one_right hK.le hpow) (Real.exp_le_exp.mpr hp) (exp_pos _).le hK.le
    _ = _ := by
      rw [heatKernel,if_pos hh,Real.exp_add]
      field_simp

theorem weighted_start (hK : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hH : 32 ≤ H) (hs : 1 ≤ s) (hs' : s ≤ 3) (μ : State) {C₀ : ℝ}
    (hμ : (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀) :
    (∫ y, V K e R s y ∂μ.toMeasure) ≤ K * Real.sqrt (2 * Real.pi * H) * exp (R^2/H) * C₀ := by
  have hh : 0 < H := by linarith
  have hi : Integrable (heatKernel H) μ.toMeasure := by
    refine .of_bound (continuous_heatKernel hh).aestronglyMeasurable
      (Real.sqrt (2 * Real.pi * H))⁻¹ ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (heatKernel_pos hh y).le, heatKernel, if_pos hh]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  let a := K * Real.sqrt (2 * Real.pi * H) * exp (R^2/H)
  have ha : 0 ≤ a := by unfold a; positivity
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    (V_pos hK (by linarith : 0 < s)).le) (hi.const_mul a)
      (ae_of_all _ (profile_weight hK he hR hH hs hs'))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hμ ha

theorem terminal_cover {η δ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hk : 1 ≤ K) (he : δ^e = η) (R y : ℝ) :
    (Metric.ball (0:ℝ) R).indicator (fun _ => 1/η) y ≤ V K e R δ y := by
  by_cases h : y ∈ Metric.ball (0:ℝ) R
  · rw [indicator_of_mem h]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
    simp only [V,square,max_eq_right (sub_nonpos.mpr h.le),ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero,mul_one,Real.rpow_neg hδ.le,he,
      one_div]
    exact le_mul_of_one_le_left (inv_pos.mpr hη).le hk
  · rw [indicator_of_notMem h]
    exact (V_pos (by linarith : 0 < K) hδ).le

section Average
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Set ℝ} {u : Ω → ℝ → ℝ}

/-- Averaging a pointwise lower-tail probability under the original law.
The density need only be controlled at almost every point of J. -/
theorem interval_average_upper (hJ : MeasurableSet J) (hf : volume J ≠ ∞)
    (hj : 0 < volume.real J) (hu : Measurable (Function.uncurry u))
    (hn : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict J, 0 ≤ u ω x)
    (hi : ∀ᵐ ω ∂P, Integrable (u ω) (volume.restrict J))
    {m D η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hbad : ∀ᵐ x ∂volume.restrict J, P.real {ω | u ω x < m} ≤ D)
    {Z : Ω → ℝ} (hz : Measurable Z)
    (he : ∀ᵐ ω ∂P, Z ω = (∫ x in J, u ω x) / η) :
    (∫ ω, exp (-(Z ω)) ∂P) ≤ 2 * D + exp (-(m * volume.real J / (2*η))) := by
  let μ := (volume : Measure ℝ).restrict J
  letI : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict J from rfl,
    Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  let A := {p : Ω × ℝ | u p.1 p.2 < m}
  have ma : MeasurableSet A := measurableSet_lt hu measurable_const
  let g : Ω × ℝ → ℝ := A.indicator 1
  have ig : Integrable g (P.prod μ) := (integrable_const (1:ℝ)).indicator ma
  let b := fun ω => ∫ x, g (ω,x) ∂μ
  have ib : Integrable b P := ig.integral_prod_left
  have eb : (∫ ω, b ω ∂P) ≤ volume.real J * D := by
    unfold b
    rw [integral_integral_swap (f := fun ω x => g (ω,x)) ig]
    refine (integral_mono_ae ig.integral_prod_right (integrable_const D) ?_).trans_eq ?_
    · filter_upwards [hbad] with x hx
      have mx : MeasurableSet {ω | u ω x < m} := (measurable_id.prodMk measurable_const) ma
      exact (integral_indicator_one (μ := P) mx).trans_le hx
    · rw [integral_const,smul_eq_mul]
      simp only [μ,measureReal_restrict_apply_univ]
  let c := exp (-(m * volume.real J / (2*η)))
  let a := 2 / volume.real J
  have ha : 0 < a := by unfold a; positivity
  have hle : ∀ᵐ ω ∂P, exp (-Z ω) ≤ a * b ω + c := by
    filter_upwards [hi,hn,he,ig.prod_right_ae] with ω hω hp hz' ig'
    have hb : 0 ≤ b ω := integral_nonneg (fun x =>
      indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases h : volume.real J / 2 ≤ b ω
    · have h1 : 1 ≤ a * b ω := by
        unfold a
        rw [div_mul_eq_mul_div,le_div_iff₀ hj]
        linarith
      have h0 : 0 ≤ Z ω := by
        rw [hz']
        exact div_nonneg (integral_nonneg_of_ae hp) hη.le
      exact (exp_le_one_iff.mpr (neg_nonpos.mpr h0)).trans
        (h1.trans (le_add_of_nonneg_right (exp_pos _).le))
    · have point : ∀ᵐ x ∂μ, m ≤ u ω x + m * g (ω,x) := by
        filter_upwards [hp] with x hx
        by_cases h' : (ω,x) ∈ A
        · simp only [g,indicator_of_mem h',Pi.one_apply,mul_one]
          exact le_add_of_nonneg_left hx
        · simp only [g,indicator_of_notMem h',mul_zero,add_zero]
          exact le_of_not_gt h'
      have hl := integral_mono_ae (integrable_const m) (hω.add (ig'.const_mul m)) point
      simp only [Pi.add_apply] at hl
      rw [integral_const,smul_eq_mul,integral_add hω (ig'.const_mul m),integral_const_mul] at hl
      change μ.real univ * m ≤ (∫ x, u ω x ∂μ) + m*b ω at hl
      rw [show μ.real univ = volume.real J from measureReal_restrict_apply_univ J] at hl
      have hz1 : m * volume.real J / (2*η) ≤ Z ω := by
        rw [hz', show m * volume.real J / (2*η) = (m * volume.real J / 2) / η by ring]
        apply div_le_div_of_nonneg_right _ hη.le
        change m * volume.real J / 2 ≤ ∫ x, u ω x ∂μ
        nlinarith
      exact (exp_le_exp.mpr (neg_le_neg hz1)).trans
        (le_add_of_nonneg_left (mul_nonneg ha.le hb))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    ((ib.const_mul a).add (integrable_const c)) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ib.const_mul a) (integrable_const c),integral_const_mul]
  have e : a * (volume.real J * D) = 2 * D := by unfold a; field_simp
  simpa [c] using add_le_add ((mul_le_mul_of_nonneg_left eb ha.le).trans_eq e) (le_refl c)

end Average

theorem increment_from_gap {G : State → ℝ} (hc : StartConvex G) (μ π₀ : State)
    {M z L : ℝ} (hM : 1 ≤ M) (hz : z ∈ Icc (0:ℝ) 1)
    (hl : L ≤ G μ) (hg : G (μ + M.toNNReal • π₀) ≤ L/2) :
    L/(2*M) * z ≤ G μ - G (μ + z.toNNReal • π₀) := by
  have hm : 0 < M := by linarith
  let a := (z/M).toNNReal
  let b := (1-z/M).toNNReal
  have haz : 0 ≤ z/M := div_nonneg hz.1 hm.le
  have ha1 : z/M ≤ 1 := (div_le_one hm).mpr (hz.2.trans hM)
  have ea : (a:ℝ) = z/M := Real.coe_toNNReal _ haz
  have eb : (b:ℝ) = 1-z/M := Real.coe_toNNReal _ (sub_nonneg.mpr ha1)
  have eab : a+b=1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add,ea,eb,NNReal.coe_one]
    ring
  have em : a * M.toNNReal = z.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,ea,Real.coe_toNNReal M hm.le,Real.coe_toNNReal z hz.1,
      div_mul_cancel₀ _ hm.ne']
  have h := hc (μ+M.toNNReal • π₀) μ a b eab
  rw [smul_add,smul_smul,em,add_right_comm,← add_smul,eab,one_smul,ea,eb] at h
  have h' := mul_le_mul_of_nonneg_left (show L/2 ≤ G μ - G (μ + M.toNNReal • π₀)
    by linarith) haz
  rw [show L/(2*M) * z = z/M*(L/2) by ring]
  linarith

end Unified.Laplace30.Coarse
