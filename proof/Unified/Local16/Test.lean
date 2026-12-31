import Unified.Local16.Budget

/-! Arbitrary predictable indicators supported by a deterministic window of
finite original intensity. The indicator may depend on the history. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P]

structure Test (a : Index) (F : Filtration ℝ≥0 m) where
  k : Ω × Point → ℝ
  A : Window a
  pred : MarkedPredictable F k
  binary : ∀ z, k z = 0 ∨ k z = 1
  supp : ∀ z, z.2 ∉ A.carrier → k z = 0

namespace Test
variable (w : Test a F) (D : MarkedPRM a P F)

theorem bound (z) : ‖w.k z‖ ≤ 1 := by
  rcases w.binary z with h | h <;> simp [h]

theorem simple : SimpleWindow a F w.k := ⟨w.pred, ⟨1,w.bound⟩,w.A,w.supp⟩

def delta (r : ℝ) (z : Ω × Point) := -r * w.k z

theorem delta_simple (r : ℝ) : SimpleWindow a F (w.delta r) := by
  refine ⟨Measurable.mul measurable_const w.pred, ⟨|r|, ?_⟩, w.A,
    fun z hz => by simp [delta, w.supp z hz]⟩
  intro z
  rcases w.binary z with h | h <;> simp [delta, h, Real.norm_eq_abs, abs_nonneg]

theorem delta_one (r : ℝ) (P : Measure Ω) : LocalOne a P (w.delta r) := by
  intro t
  exact ae_of_all _ fun ω => (section_int (w.delta_simple r) ω).integrableOn.hasFiniteIntegral

def count (t : ℝ≥0) (ω : Ω) := ∫ p in before t, w.k (ω,p) ∂D.N ω

def mass (t : ℝ≥0) (ω : Ω) := ∫ p in before t, w.k (ω,p) ∂intensity a

theorem count_eq (t : ℝ≥0) :
    w.count D t = fun ω => D.value w.k t ω + w.mass t ω := by
  funext ω
  unfold count MarkedPRM.value raw mass before
  rw [sub_add_cancel]

theorem value_delta (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    D.value (w.delta r) t ω = -r * w.count D t ω - -r * w.mass t ω := by
  unfold MarkedPRM.value raw delta count mass before
  rw [integral_const_mul, integral_const_mul]

theorem section_bound {f : Ω × Point → ℝ} {M : ℝ} (h : ∀ z, ‖f z‖ ≤ M)
    (hs : ∀ z, z.2 ∉ w.A.carrier → f z = 0) (t : ℝ≥0) (ω : Ω) :
    ‖∫ p in before t, f (ω,p) ∂intensity a‖ ≤ M * (intensity a).real w.A.carrier := by
  rw [cut w.A _ (fun p hp => hs (ω,p) hp)]
  have hm : 0 ≤ M := (norm_nonneg _).trans (h (ω,(0,0,0)))
  have hle := measure_mono (inter_subset_left (s := w.A.carrier) (t := before t))
    (μ := intensity a)
  refine (norm_setIntegral_le_of_norm_le_const (hle.trans_lt
    (lt_top_iff_ne_top.mpr w.A.finite)) (fun p _ => h (ω,p))).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono w.A.finite hle) hm

theorem section_integrable {f : Ω × Point → ℝ} {M : ℝ} (hf : Measurable f)
    (h : ∀ z, ‖f z‖ ≤ M) (hs : ∀ z, z.2 ∉ w.A.carrier → f z = 0)
    (t : ℝ≥0) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable (fun ω => ∫ p in before t, f (ω,p) ∂intensity a) Q :=
  (integrable_const (M * (intensity a).real w.A.carrier)).mono'
    (hf.stronglyMeasurable.integral_prod_right'
      (ν := (intensity a).restrict (before t))).aestronglyMeasurable
    (ae_of_all _ (w.section_bound h hs t))

theorem value_memLp (t : ℝ≥0) : MemLp (D.value w.k t) 2 P := by
  have hh := (D.value_ae w.simple t).trans (D.process_ae w.pred w.simple.square t)
  exact (Lp.memLp _).ae_eq hh.symm

variable {g : Ω × Point → ℝ}

def weight (g : Ω × Point → ℝ) (z : Ω × Point) := Real.exp (-g z) * w.k z

def charge (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ p in before t, w.weight g (ω,p) ∂intensity a

theorem weight_bound (hb : ∀ z, |g z| ≤ 1) (z) : ‖w.weight g z‖ ≤ Real.exp 1 := by
  rw [weight, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (w.bound z)).trans
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hb z)))

theorem weight_support (g : Ω × Point → ℝ) (z) (hz : z.2 ∉ w.A.carrier) :
    w.weight g z = 0 := by simp [weight, w.supp z hz]

theorem weight_simple (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1) :
    SimpleWindow a F (w.weight g) :=
  ⟨Measurable.mul (Measurable.exp (Measurable.neg hg)) w.pred,
    ⟨_,w.weight_bound hb⟩,w.A,w.weight_support g⟩

theorem shifted_bound (hb : ∀ z, |g z| ≤ 1) (r : ℝ) (z) :
    |(g + w.delta r) z| ≤ 1 + |r| := by
  exact (abs_add_le (g z) (w.delta r z)).trans (add_le_add (hb z) (by
    rcases w.binary z with h | h <;> simp [delta, h, abs_nonneg]))

theorem shifted_psi (g : Ω × Point → ℝ) (r : ℝ) (z) :
    psi ((g + w.delta r) z) =
      psi (g z) + ((Real.exp r - 1) * w.weight g z - r * w.k z) := by
  rcases w.binary z with h | h
  · simp [delta, h, weight]
  · simp only [Pi.add_apply, delta, weight, h, psi, mul_one,
      show -(g z + -r) = r + -g z by ring, Real.exp_add]
    ring

end Test
end Unified.Local16
