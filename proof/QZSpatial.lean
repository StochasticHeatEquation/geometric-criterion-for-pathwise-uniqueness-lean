import QZMeasured
import QZScalar
import TQZBump

/-! A fixed nonnegative space-time test.  For the h derivative we use
the adjoint h φ' + (1+τ) φ. Both spatial terms occur with their
distributional signs and are bounded independently of the small scale. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff
namespace Unified.QuantZoom

theorem chi_support : tsupport χ ⊆ region := by
  apply closure_minimal _ region_compact.isClosed
  intro p hp
  have h : bump (p.1-2) * bump p.2 ≠ 0 := hp
  have a {t : ℝ} (ht : bump t ≠ 0) : -1 ≤ t ∧ t ≤ 1 := by
    have l : 0 < 2-2*t^2 :=
      lt_of_not_ge fun e => ht (Real.smoothTransition.zero_of_nonpos e)
    constructor <;> nlinarith [sq_nonneg (t+1),sq_nonneg (t-1)]
  have s := a (left_ne_zero_of_mul h)
  exact ⟨⟨by linarith [s.1],by linarith [s.2]⟩,a (right_ne_zero_of_mul h)⟩

theorem chi_derivatives (s x : ℝ) :
    deriv (fun t => χ (t,x)) s = χs (s,x) ∧
      deriv (deriv (fun y => χ (s,y))) x = χxx (s,x) := by
  have d := contDiff_infty_iff_deriv.mp bump_smooth
  constructor
  · have e := ((d.1 (s-2)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const 2)).mul_const
      (bump x)
    simpa only [Function.comp_def,mul_one,χ,χs] using e.deriv
  have e : deriv (fun y => χ (s,y)) = fun y => bump (s-2) * deriv bump y :=
    funext fun y => ((d.1 y).hasDerivAt.const_mul (bump (s-2))).deriv
  rw [e]
  exact (((contDiff_infty_iff_deriv.mp d.2).1 x).hasDerivAt.const_mul (bump (s-2))).deriv

theorem chi_int : IntegrableOn χ region :=
  chi_smooth.continuous.continuousOn.integrableOn_compact region_compact

theorem chi_mass : 0 < ∫ p in region, χ p := by
  let O := (Ioo (3/2:ℝ) (5/2)) ×ˢ Ioo (-1/2:ℝ) (1/2)
  have ne : O.Nonempty := ⟨(2,0),by norm_num [O]⟩
  have op : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have sub : O ⊆ Function.support χ ∩ region := by
    rintro ⟨s,x⟩ ⟨⟨s₁,s₂⟩,⟨x₁,x₂⟩⟩
    change 3/2 < s at s₁
    change s < 5/2 at s₂
    change -1/2 < x at x₁
    change x < 1/2 at x₂
    have a : bump (s-2) = 1 := Real.smoothTransition.one_of_one_le (by
      nlinarith [mul_pos (sub_pos.mpr s₁) (sub_pos.mpr s₂)])
    have b : bump x = 1 := Real.smoothTransition.one_of_one_le (by
      nlinarith [mul_pos (sub_pos.mpr x₁) (sub_pos.mpr x₂)])
    exact ⟨by simp [Function.mem_support,χ,a,b],
      show 1 ≤ s ∧ s ≤ 3 from ⟨by linarith,by linarith⟩,
      show -1 ≤ x ∧ x ≤ 1 from ⟨by linarith,by linarith⟩⟩
  rw [integral_pos_iff_support_of_nonneg chi_nonneg chi_int,Measure.restrict_apply' region_meas]
  exact (op.measure_pos volume ne).trans_le (measure_mono sub)

def sourceCap (B : ℝ) (p : ℝ × ℝ) :=
  |χs p| * (B+B) + |χxx p / 2| * B

theorem cap_int (B : ℝ) : IntegrableOn (sourceCap B) region := by
  have d := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have e := (contDiff_infty_iff_deriv.mp d).2
  have a : Continuous χs :=
    (d.continuous.comp (continuous_fst.sub continuous_const)).mul
      (bump_smooth.continuous.comp continuous_snd)
  have b : Continuous χxx :=
    (bump_smooth.continuous.comp (continuous_fst.sub continuous_const)).mul
      (e.continuous.comp continuous_snd)
  have c : Continuous (sourceCap B) :=
    (a.abs.mul continuous_const).add ((b.div_const 2).abs.mul continuous_const)
  exact c.continuousOn.integrableOn_compact region_compact

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω]

def expectedH (Q : Measure Ω) (X : Paths.Process Ω) (α j k : ℝ)
    (B : Polynomial ℝ) (h : ℝ) (p : ℝ × ℝ) :=
  ∫ w, primitive α j k B (Z k h p.2 (X p.1.toNNReal w)) ∂Q

def mainTerm (Q : Measure Ω) (X : Paths.Process Ω) (α j k : ℝ) (P : Polys) (h : ℝ) :=
  ∫ p in region, χ p * expected Q X α j k P h p

def sourceTerm (Q : Measure Ω) (X : Paths.Process Ω) (α j k : ℝ) (P : Polys) (h : ℝ) :=
  ∫ p in region, χs p * (expected Q X α j k P h p - expectedH Q X α j k P.bB h p) +
    (χxx p / 2) * expectedH Q X α j k P.bF h p

/-- Restriction of certificate-drift to φ(h)χ(s,x). The two section
integrability assertions are derived from the actual path and boundedness. -/
structure DriftData (Q : Measure Ω) (X : Paths.Process Ω) (α j k τ : ℝ) (P : Polys) : Prop where
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region, ∀ ν : FiniteMeasure ℝ,
    |psi α j k P h p.2 ν| ≤ B ∧
    |primitive α j k P.bB (Z k h p.2 ν)| ≤ B ∧
    |primitive α j k P.bF (Z k h p.2 ν)| ≤ B
  tested : DriftTests (mainTerm Q X α j k P) (sourceTerm Q X α j k P) τ

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Paths.Process Ω}
    {α j k τ ρ : ℝ} {P : Polys}

private theorem expected_bound {f : Ω → ℝ} {B : ℝ} (h : ∀ w, |f w| ≤ B) :
    |∫ w, f w ∂Q| ≤ B := by
  have g := norm_integral_le_of_norm_le_const (μ := Q) (f := f) (C := B)
    (ae_of_all _ fun w => (Real.norm_eq_abs (f w)).trans_le (h w))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using g

variable {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}

theorem DriftData.samples (dr : DriftData Q X α j k τ P)
    (path : Paths.PathData Q F α μ X u) (r : Regime α j k) :
    ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
      Integrable (fun w => psi α j k P h p.2 (X p.1.toNNReal w)) Q := by
  obtain ⟨B,_,b⟩ := dr.bounded
  intro h hh p hp
  exact sample_int path r hh.1 p (B := B) fun ν => (b h hh p hp ν).1

theorem DriftData.spatial (dr : DriftData Q X α j k τ P)
    (path : Paths.PathData Q F α μ X u) (r : Regime α j k) :
    ∀ h ∈ Ioo (0:ℝ) 2, IntegrableOn (fun p => χ p * expected Q X α j k P h p) region := by
  obtain ⟨B,_,b⟩ := dr.bounded
  intro h hh
  refine (chi_int.integrable.mul_const B).mono' ((chi_smooth.continuous.measurable.mul
    (expected_meas path r P hh.1)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem region_meas] with p hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (chi_nonneg p)]
  exact mul_le_mul_of_nonneg_left
    (expected_bound (fun w => (b h hh p hp (X p.1.toNNReal w)).1)) (chi_nonneg p)

theorem integrate_drift (dr : DriftData Q X α j k τ P)
    (path : Paths.PathData Q F α μ X u) (r : Regime α j k)
    (hr : 0 < ρ) (hu : τ < 1)
    (low : ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
       c * h^ρ ≤ expected Q X α j k P h p) : τ ≤ ρ := by
  obtain ⟨c,hc,l⟩ := low
  obtain ⟨B,hB,b⟩ := dr.bounded
  let M := ∫ p in region, χ p
  let C := ∫ p in region, sourceCap B p
  have hM : 0 < M := chi_mass
  have hC : 0 ≤ C := integral_nonneg fun p =>
    add_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hB hB)) (mul_nonneg (abs_nonneg _) hB)
  have ep (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 2) (p : ℝ × ℝ) (hp : p ∈ region) :
      |expected Q X α j k P h p| ≤ B :=
    expected_bound (fun w => (b h hh p hp (X p.1.toNNReal w)).1)
  refine exponent_of_drift (mul_pos hM hc) (mul_nonneg hM.le hB) hC hr hu ?_ ?_ ?_ dr.tested
  · intro h hh
    rw [mul_assoc,show M = ∫ p in region, χ p by rfl,← integral_mul_const]
    exact setIntegral_mono_on (chi_int.integrable.mul_const _) (dr.spatial path r h hh) region_meas
      (fun p hp => mul_le_mul_of_nonneg_left (l h hh p hp) (chi_nonneg _))
  · intro h hh
    rw [show M = ∫ p in region, χ p by rfl,← integral_mul_const]
    exact setIntegral_mono_on (dr.spatial path r h hh) (chi_int.integrable.mul_const _) region_meas
      (fun p hp => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ep h hh p hp))
        (chi_nonneg _))
  intro h hh
  unfold sourceTerm
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (cap_int B) ?_
  filter_upwards [ae_restrict_mem region_meas] with p hp
  have eb : |expectedH Q X α j k P.bB h p| ≤ B :=
    expected_bound (fun w => (b h hh p hp (X p.1.toNNReal w)).2.1)
  have ef : |expectedH Q X α j k P.bF h p| ≤ B :=
    expected_bound (fun w => (b h hh p hp (X p.1.toNNReal w)).2.2)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (ep h hh p hp) eb)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ef (abs_nonneg _))

end Unified.QuantZoom
