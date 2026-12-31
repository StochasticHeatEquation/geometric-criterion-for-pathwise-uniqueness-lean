import Unified.Stable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory09

/-- C is the original quadratic mean, D the symmetrized cross mean and
E the value at the incoming atom. The denominator uses the updated mass. -/
def mix (C D E x : ℝ) : ℝ := (C + 2*x*D + x^2*E) / (1+x)^2

variable {C D E x : ℝ}

theorem mix_unit (hc : |C| ≤ 1) (hd : |D| ≤ 1) (he : |E| ≤ 1) (hx : 0 ≤ x) :
    |mix C D E x| ≤ 1 := by
  rw [mix, abs_div, abs_of_pos (show 0 < (1+x)^2 by positivity), div_le_iff₀ (by positivity)]
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left hd₁ hx, mul_le_mul_of_nonneg_left he₁ (sq_nonneg x)]
  · linarith [mul_le_mul_of_nonneg_left hd₂ hx, mul_le_mul_of_nonneg_left he₂ (sq_nonneg x)]

theorem mix_change (hc : |C| ≤ 1) (hd : |D| ≤ 1) (he : |E| ≤ 1) (hx : 0 ≤ x) :
    |mix C D E x - C| ≤ 4*x ∧ |mix C D E x - C| ≤ 2 := by
  refine ⟨?_, (abs_sub _ _).trans (by linarith [mix_unit hc hd he hx])⟩
  have h₁ : |D-C| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have h₂ : |E-C| ≤ 2 := (abs_sub _ _).trans (by linarith)
  rw [show mix C D E x - C = (2*x*(D-C)+x^2*(E-C))/(1+x)^2 by
        unfold mix; field_simp; ring,
      abs_div, abs_of_pos (show 0 < (1+x)^2 by positivity), div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*x by positivity), abs_mul, abs_of_nonneg (sq_nonneg x)]
  linarith [mul_le_mul_of_nonneg_left h₁ hx, mul_le_mul_of_nonneg_left h₂ (sq_nonneg x),
    sq_nonneg x, show 0 ≤ x^3 by positivity]

def cost (x : ℝ) := min (x^2) x

theorem mix_remainder (hc : |C| ≤ 1) (hd : |D| ≤ 1) (he : |E| ≤ 1) (hx : 0 ≤ x) :
    |mix C D E x - C - x*(2*(D-C))| ≤ 8 * cost x := by
  have h₁ : |D-C| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hs : |mix C D E x - C - x*(2*(D-C))| ≤ 8*x^2 := by
    rw [show mix C D E x - C - x*(2*(D-C)) =
        x^2*((E-C)-(4+2*x)*(D-C))/(1+x)^2 by unfold mix; field_simp; ring,
      abs_div, abs_of_pos (show 0 < (1+x)^2 by positivity), div_le_iff₀ (by positivity),
      abs_mul, abs_of_nonneg (sq_nonneg x)]
    rw [mul_comm 8, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
    have hl := abs_le.mp hc
    have hd' := abs_le.mp hd
    have he' := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith [hl.1, hl.2, hd'.1, hd'.2, he'.1, he'.2,
      mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hx,
      mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hx, sq_nonneg x]
  have hl : |mix C D E x - C - x*(2*(D-C))| ≤ 8*x := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hx, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [(mix_change hc hd he hx).1]
  unfold cost
  rcases min_choice (x^2) x with h|h
  · rwa [h]
  · rwa [h]

/-- Product rule with a scalar factor A. Only the scalar regularity
bounds are inputs, independently of the kernel and the overshoot. -/
theorem test_remainder (hc : |C| ≤ 1) (hd : |D| ≤ 1) (he : |E| ≤ 1) (hx : 0 ≤ x)
    {A B L M : ℝ} (ha : |A| ≤ M) (hb : |B-A| ≤ M*x)
    (hr : |B-A-x*L| ≤ M*cost x) :
    |B*mix C D E x - A*C - x*(L*C + A*(2*(D-C)))| ≤ 13*M*cost x := by
  have hm := (abs_nonneg A).trans ha
  have hq : 0 ≤ cost x := le_min (sq_nonneg x) hx
  have h := mix_change hc hd he hx
  have hcross : |(B-A)*(mix C D E x-C)| ≤ 4*M*cost x := by
    rw [abs_mul]
    unfold cost
    rcases min_choice (x^2) x with h'|h'
    · rw [h']
      exact (mul_le_mul hb h.1 (abs_nonneg _) (by positivity)).trans (by right; ring)
    · rw [h']
      exact (mul_le_mul hb h.2 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  rw [show B*mix C D E x - A*C - x*(L*C + A*(2*(D-C))) =
    (B-A-x*L)*C + A*(mix C D E x-C-x*(2*(D-C))) + (B-A)*(mix C D E x-C) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hcross).trans ?_)
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hr hc (abs_nonneg _) (mul_nonneg hm hq),
    mul_le_mul ha (mix_remainder hc hd he hx) (abs_nonneg _) hm]

theorem marks_pos (a : Stable.Index) : ∀ᵐ x ∂Stable.marks a, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp, Stable.marks_nonpositive]

theorem cost_integrable (a : Stable.Index) : Integrable cost (Stable.marks a) := by
  have hs : IntegrableOn cost (Ioc 0 1) (Stable.marks a) := by
    refine ((Stable.small_square a (r := 2) (by norm_num)).mono_set
      (show Ioc (0:ℝ) 1 ⊆ Ioo 0 2 from fun x h => ⟨h.1, by linarith [h.2]⟩)).mono'
        (by unfold cost; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cost x from le_min (sq_nonneg _) hx.1.le)]
    exact min_le_left _ _
  have hl : IntegrableOn cost (Ioi 1) (Stable.marks a) := by
    refine (Stable.large_first a zero_lt_one).mono' (by unfold cost; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cost x from le_min (sq_nonneg _) (zero_le_one.trans hx.le))]
    exact min_le_right _ _
  have hu := hs.union hl
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (marks_pos a)] at hu
  exact hu

#print axioms test_remainder
#print axioms cost_integrable
end Unified.Theory09

namespace Unified.Theory09

/-- Stay in the original physical mark b. This also works at a vanishing
weight and avoids any change of variables in a random intensity. -/
theorem cost_scale {q H b : ℝ} (hq : 0 ≤ q) (hqH : q ≤ H) (hb : 0 ≤ b) :
    cost (q*b) ≤ (H^2 + H)*cost b := by
  have hH := hq.trans hqH
  unfold cost
  rcases min_choice (b^2) b with h|h
  · rw [h]
    refine (min_le_left _ _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg b)
  · rw [h]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) hb)

def remainder (A B L C D E x : ℝ) :=
  B*mix C D E x - A*C - x*(L*C + A*(2*(D-C)))

/-- The base measure may include probability, stopped time and space.
U is the density clock rate and q the exact weight divided by z. -/
theorem stopped_jump_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (a : Stable.Index) {U q A L : Ω → ℝ} {B : Ω → ℝ → ℝ}
    {M H : ℝ} (hm : 0 ≤ M)
    (hu : Integrable U μ) (hu₀ : ∀ᵐ w ∂μ, 0 ≤ U w)
    (hq : ∀ᵐ w ∂μ, q w ∈ Icc 0 H)
    (hs : ∀ᵐ w ∂μ, |A w| ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
      |B w x - A w| ≤ M*x ∧ |B w x - A w - x*L w| ≤ M*cost x)
    {C D E : ℕ → Ω → ℝ} {c d e : Ω → ℝ}
    (hk : ∀ n, ∀ᵐ w ∂μ, |C n w| ≤ 1 ∧ |D n w| ≤ 1 ∧ |E n w| ≤ 1)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => C n w) atTop (𝓝 (c w)) ∧
      Tendsto (fun n => D n w) atTop (𝓝 (d w)) ∧ Tendsto (fun n => E n w) atTop (𝓝 (e w)))
    (hmeas : ∀ n, AEStronglyMeasurable (fun p : Ω × ℝ =>
        U p.1 * remainder (A p.1) (B p.1 (q p.1*p.2)) (L p.1)
          (C n p.1) (D n p.1) (E n p.1) (q p.1*p.2)) (μ.prod (Stable.marks a))) :
    Tendsto (fun n => ∫ p : Ω × ℝ, U p.1 * remainder (A p.1) (B p.1 (q p.1*p.2))
      (L p.1) (C n p.1) (D n p.1) (E n p.1) (q p.1*p.2) ∂μ.prod (Stable.marks a))
      atTop (𝓝 (∫ p : Ω × ℝ, U p.1 * remainder (A p.1) (B p.1 (q p.1*p.2))
      (L p.1) (c p.1) (d p.1) (e p.1) (q p.1*p.2) ∂μ.prod (Stable.marks a))) := by
  have hf := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Stable.marks a)
  have hg := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := Stable.marks a)
  refine tendsto_integral_of_dominated_convergence _ hmeas
    (hu.mul_prod ((cost_integrable a).const_mul (13*M*(H^2+H)))) ?_ ?_
  · intro n
    filter_upwards [hf.ae hu₀, hf.ae hq, hf.ae hs, hf.ae (hk n), hg.ae (marks_pos a)]
      with p hp hq' hs' hk' hb
    have hx := mul_nonneg hq'.1 hb.le
    have hr := test_remainder hk'.1 hk'.2.1 hk'.2.2 hx hs'.1
      (hs'.2 _ hx).1 (hs'.2 _ hx).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    refine mul_le_mul_of_nonneg_left (hr.trans ?_) hp
    rw [mul_assoc (13*M)]
    exact mul_le_mul_of_nonneg_left (cost_scale hq'.1 hq'.2 hb.le) (by positivity)
  · filter_upwards [hf.ae ht] with p ht'
    obtain ⟨hc,hd,he⟩ := ht'
    unfold remainder mix
    simp only [div_eq_mul_inv]
    exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul
      (((hc.add (tendsto_const_nhds.mul hd)).add (tendsto_const_nhds.mul he)).mul
        tendsto_const_nhds)).sub (tendsto_const_nhds.mul hc)).sub
          (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hc).add
            (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hd.sub hc))))))

#print axioms stopped_jump_limit
end Unified.Theory09
