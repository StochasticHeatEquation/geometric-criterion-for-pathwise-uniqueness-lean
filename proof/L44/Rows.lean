import L44.Cone
import L44.ReadTerms

open MeasureTheory Set Filter
noncomputable section
namespace Unified.DotTakeover.L44

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {θ : ℝ} {k l : α → β → ℝ} {f g : α → ℝ}

structure Rows (ν : Measure β) (θ : ℝ) (k : α → β → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ x y, 0 ≤ k x y
  mem : ∀ x, Integrable (k x) ν
  bound : ∀ x, (∫ y, k x y ∂ν) ≤ θ

def act (μ : Measure α) (k : α → β → ℝ) (f : α → ℝ) (y : β) :=
  ∫ x, f x * k x y ∂μ

variable [SFinite ν]

theorem Rows.prod (h : Rows ν θ k) (hf : Integrable f μ) :
    Integrable (fun z : α × β => f z.1 * k z.1 z.2) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : α × β => f z.1 * k z.1 z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul h.meas.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x => (h.mem x).const_mul (f x),?_⟩
  have hi := hf.norm.mul_const θ
  refine hi.mono' ?_ ?_
  · simp only [norm_mul,Real.norm_of_nonneg (h.nonneg _ _),integral_const_mul]
    exact hf.norm.aestronglyMeasurable.mul h.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  simp only [norm_mul,Real.norm_of_nonneg (h.nonneg _ _),integral_const_mul,
    Real.norm_of_nonneg (integral_nonneg (h.nonneg _)),norm_norm]
  exact mul_le_mul_of_nonneg_left (h.bound x) (norm_nonneg _)

variable [SFinite μ]

theorem Rows.apply_le (h : Rows ν θ l) (hk : ∀ x y, PosLe (k x y) (l x y))
    (hg : Integrable g μ) (hfg : ∀ᵐ x ∂μ, PosLe (f x) (g x)) :
    ∀ᵐ y ∂ν, PosLe (act μ k f y) (act μ l g y) := by
  filter_upwards [(h.prod hg).prod_left_ae] with y hy
  apply PosLe.integral _ hy
  filter_upwards [hfg] with x hx
  exact hx.times (hk x y)

omit [SFinite ν] in
theorem Rows.scale {d : α → ℝ} {D : ℝ} (h : Rows ν θ k) (hm : Measurable d)
    (hb : ∀ x, 0 ≤ d x ∧ d x ≤ D) :
    Rows ν (D * θ) (fun x y => d x * k x y) := by
  refine ⟨(hm.comp measurable_fst).mul h.meas,fun x y => mul_nonneg (hb x).1 (h.nonneg x y),
    fun x => (h.mem x).const_mul _,?_⟩
  intro x
  rw [integral_const_mul]
  exact mul_le_mul (hb x).2 (h.bound x) (integral_nonneg (h.nonneg x)) ((hb x).1.trans (hb x).2)

omit [SFinite ν] in
theorem Rows.pull {γ : Type*} [MeasurableSpace γ] {a : γ → α} (h : Rows ν θ k)
    (ha : Measurable a) : Rows ν θ (fun x => k (a x)) :=
  ⟨h.meas.comp ((ha.comp measurable_fst).prodMk measurable_snd),
    fun _ => h.nonneg _,fun _ => h.mem _,fun _ => h.bound _⟩

omit [SFinite ν] in
theorem Rows.of_le (h : Rows ν θ l) (hm : Measurable (Function.uncurry k))
    (hk : ∀ x y, PosLe (k x y) (l x y)) : Rows ν θ k := by
  refine ⟨hm,fun x y => (hk x y).1,?_,?_⟩
  · intro x
    refine (h.mem x).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hk x y).1]
    exact (hk x y).2
  intro x
  exact (PosLe.integral (ae_of_all _ (hk x)) (h.mem x)).2.trans (h.bound x)

omit [SFinite ν] in
theorem Rows.contract {A : α → α → ℝ} (h : Rows μ θ A) :
    Cone.Contract μ θ (act μ A) := by
  constructor
  · intro f g hf hg he
    filter_upwards [(h.prod hf).prod_left_ae,(h.prod hg).prod_left_ae] with y hx hy
    apply integral_mono_ae hx hy
    filter_upwards [he] with x hle
    exact mul_le_mul_of_nonneg_right hle (h.nonneg x y)
  · intro f g hf hg
    filter_upwards [(h.prod hf).prod_left_ae,(h.prod hg).prod_left_ae] with y hx hy
    simp only [act,Pi.sub_apply,sub_mul]
    exact integral_sub hx hy
  intro f hf hn
  have hi := h.prod hf
  refine ⟨hi.integral_prod_right,?_⟩
  unfold act
  rw [← integral_integral_swap (f := fun x y => f x * A x y) hi, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left (hf.const_mul _)
  filter_upwards [hn] with x hx
  rw [integral_const_mul,mul_comm θ]
  exact mul_le_mul_of_nonneg_left (h.bound x) hx

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.Rows.contract
#print axioms Unified.DotTakeover.L44.Rows.apply_le
