import Unified.DampLimit
import Unified.DampOrder

/-! Iterate the bounded absorption correction. The heat profile may blow up at zero. -/
open MeasureTheory Set SheTheorem Filter
open scoped Topology
noncomputable section
namespace Unified.Absorption

structure Scheme where
  A : Set ℝ
  n : ℝ
  ξ : ℝ
  γ : ℝ
  c : ℝ
  support : MeasurableSet A
  radius : 0 ≤ n
  shift : 0 < ξ
  power : γ ∈ Icc 0 1
  drift : 0 ≤ c

namespace Scheme
variable (p : Scheme)
def C := 1 + p.c * (p.γ * p.ξ ^ (p.γ-1))
def M := p.c * p.n ^ p.γ
theorem Cpos : 0 < p.C := by
  unfold C
  have hc := p.drift
  have hg := p.power.1
  have hx := p.shift
  positivity
theorem Mnonneg : 0 ≤ p.M := mul_nonneg p.drift (Real.rpow_nonneg p.radius _)

def react (q : Family) : Family := fun μ t y =>
  cutoff p.A p.n p.ξ p.γ y (HeatStart.evolve μ t y - q μ t y)

def source (q : Family) : Family := fun μ t y =>
  p.C * q μ t y + p.c * p.react q μ t y

def Good (q : Family) : Prop := Joint q ∧ ∀ μ t, 0 < t → ∀ y, q μ t y ∈ Icc 0 (p.M*t)

variable {q : Family}

theorem react_bounds (q : Family) (μ : Start) (t y : ℝ) :
    p.react q μ t y ∈ Icc 0 (p.n ^ p.γ) := by
  have h := cutoff_bounds p.A p.radius p.shift.le p.power.1 p.power.2 y
    (HeatStart.evolve μ t y - q μ t y)
  refine ⟨h.1,h.2.trans ?_⟩
  by_cases hy : y ∈ Icc (-p.n) p.n
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    exact Real.rpow_nonneg p.radius _

theorem react_joint (h : Joint q) : Joint (p.react q) := by
  have hh := joint_heat
  unfold Joint at h hh
  exact (measurable_cutoff p.support p.n p.ξ p.γ).comp
    (f := fun z : Start × ℝ × ℝ => (z.2.2, HeatStart.evolve z.1 z.2.1 z.2.2 - q z.1 z.2.1 z.2.2))
    (measurable_snd.snd.prodMk (hh.sub h))

theorem source_joint (h : Joint q) : Joint (p.source q) := by
  have hr := p.react_joint h
  unfold Joint at h hr
  exact (measurable_const.mul h).add (measurable_const.mul hr)

theorem source_bounds (h : p.Good q) (μ : Start) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    p.source q μ r y ∈ Icc 0 (p.C * (p.M*r) + p.M) := by
  have hq := h.2 μ r hr y
  have hb := p.react_bounds q μ r y
  exact ⟨add_nonneg (mul_nonneg p.Cpos.le hq.1) (mul_nonneg p.drift hb.1),
    add_le_add (mul_le_mul_of_nonneg_left hq.2 p.Cpos.le)
      (mul_le_mul_of_nonneg_left hb.2 p.drift)⟩

theorem source_uniform (h : p.Good q) (μ : Start) {T r : ℝ} (hr : r ∈ Ioo 0 T) (y : ℝ) :
    ‖p.source q μ r y‖ ≤ p.C * (p.M*T) + p.M := by
  have hu := p.source_bounds h μ hr.1 y
  rw [Real.norm_of_nonneg hu.1]
  exact hu.2.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr.2.le p.Mnonneg) p.Cpos.le) le_rfl)

theorem source_strip (h : p.Good q) (μ : Start) : Strip (p.source q μ) :=
  ⟨(p.source_joint h.1).sectionMeas μ, fun T => ⟨p.C * (p.M*T) + p.M,
    fun _ hr => p.source_uniform h μ hr⟩⟩

def iter : ℕ → Family
  | 0 => fun _ _ _ => 0
  | k+1 => fun μ => damp p.C (p.source (iter k) μ)

theorem good (k : ℕ) : p.Good (p.iter k) := by
  induction k with
  | zero =>
    exact ⟨measurable_const, fun _ _ ht _ => ⟨le_rfl,mul_nonneg p.Mnonneg ht.le⟩⟩
  | succ k ih =>
    refine ⟨(p.source_joint ih.1).dampMeas p.C, fun μ t ht x => ⟨?_,?_⟩⟩
    · apply setIntegral_nonneg measurableSet_Ioo
      intro r hr
      apply mul_nonneg (Real.exp_pos _).le
      exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _)
        (p.source_bounds ih μ hr.1 y).1
    · exact damp_linear p.Cpos (p.source_strip ih μ)
        (fun _ hr y => (p.source_bounds ih μ hr y).2) ht x

theorem source_difference {u v : Family} {μ ν : Start} {t y : ℝ}
    (h : HeatStart.evolve μ t y - u μ t y ≤ HeatStart.evolve ν t y - v ν t y) :
    p.source v ν t y - p.source u μ t y ≤
      p.C * (HeatStart.evolve ν t y - HeatStart.evolve μ t y) := by
  have hh := (gain_increment p.A y p.radius p.shift p.power.1 p.power.2 p.drift
    (show p.c * (p.γ * p.ξ ^ (p.γ-1)) ≤ p.C from le_add_of_nonneg_left zero_le_one) h).1
  unfold gain at hh
  unfold source react
  linarith

theorem increasing (μ : Start) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Monotone (fun k => p.iter k μ t y) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing t y with
  | zero => exact ((p.good 1).2 μ t ht y).1
  | succ k ih =>
    refine damp_mono p.Cpos.le (p.source_strip (p.good k) μ)
      (p.source_strip (p.good (k+1)) μ) ?_ t y
    intro r hr z
    have h := p.source_difference (u := p.iter (k+1)) (v := p.iter k) (μ := μ) (ν := μ)
      (t := r) (y := z) (sub_le_sub_left (ih hr z) _)
    simpa [sub_nonpos] using h

theorem comparison (k : ℕ) {μ ν : Start} (hm : μ.toMeasure ≤ ν.toMeasure)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HeatStart.evolve μ t x - p.iter k μ t x ≤ HeatStart.evolve ν t x - p.iter k ν t x := by
  induction k generalizing t x with
  | zero => exact sub_le_sub (HeatStart.mono μ hm ht x) le_rfl
  | succ k ih =>
    have h := damp_compare p.Cpos hm (p.source_strip (p.good k) μ)
      (p.source_strip (p.good k) ν) (fun r hr y => p.source_difference (ih hr y)) ht x
    rw [iter]
    linarith

end Scheme
end Unified.Absorption
