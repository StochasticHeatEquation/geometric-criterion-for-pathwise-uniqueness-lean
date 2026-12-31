import Actual.Stage
import Joint.Flow
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
abbrev Profile := ℝ → ℝ → ℝ

variable (p : Scheme) (h : Profile)

/-- The forcing h can include previously assigned point emissions. Only the
bounded correction is iterated in this inner equation. -/
def react (q : Profile) (t x : ℝ) :=
  cutoff p.A p.n p.ξ p.γ x (h t x - q t x)

def src (q : Profile) (t x : ℝ) := p.C * q t x + p.c * react p h q t x

def q : ℕ → Profile
  | 0 => fun _ _ => 0
  | n+1 => damp p.C (src p h (q n))

def correction (t x : ℝ) := ⨆ n, q p h n t x

def solve (t x : ℝ) := h t x - correction p h t x

def Good (u : Profile) :=
  Measurable (Function.uncurry u) ∧ ∀ t, 0 < t → ∀ x, u t x ∈ Icc 0 (p.M*t)

variable {p h} {t r : ℝ} {u : Profile}

theorem rc (p : Scheme) (h u : Profile) (t x : ℝ) :
    react p h u t x ∈ Icc 0 (p.n^p.γ) :=
  (Joint.evolution p).bounds x _

theorem reaction_meas (p : Scheme)
    (hh : Measurable (Function.uncurry h)) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (react p h u)) :=
  (measurable_cutoff p.support p.n p.ξ p.γ).comp
    (f:=fun z : ℝ × ℝ => (z.2,h z.1 z.2 - u z.1 z.2)) (measurable_snd.prodMk (hh.sub hu))

theorem source_bounds (h : Profile) (hu : Good p u) (hr : 0 < r) (x : ℝ) :
    src p h u r x ∈ Icc 0 (p.C*(p.M*r)+p.M) := by
  have a := hu.2 r hr x
  have b := rc p h u r x
  exact ⟨add_nonneg (mul_nonneg p.Cpos.le a.1) (mul_nonneg p.drift b.1),
    add_le_add (mul_le_mul_of_nonneg_left a.2 p.Cpos.le) (mul_le_mul_of_nonneg_left b.2 p.drift)⟩

theorem source_bound (h : Profile) (hu : Good p u) (hr : r ∈ Ioo 0 t) (x : ℝ) :
    ‖src p h u r x‖ ≤ p.C*(p.M*t)+p.M := by
  have hm := source_bounds h hu hr.1 x
  rw [Real.norm_of_nonneg hm.1]
  exact hm.2.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr.2.le p.Mnonneg) p.Cpos.le) le_rfl)

theorem source_strip (hh : Measurable (Function.uncurry h)) (hu : Good p u) :
    Strip (src p h u) :=
  ⟨(measurable_const.mul hu.1).add (measurable_const.mul (reaction_meas p hh hu.1)),
    fun t => ⟨p.C*(p.M*t)+p.M, fun _ hr => source_bound h hu hr⟩⟩

variable {ι : Type*} [MeasurableSpace ι] {U : ι → Profile}

def JointMeas (U : ι → Profile) :=
  Measurable (fun z : ι × ℝ × ℝ => U z.1 z.2.1 z.2.2)

theorem damp_meas (hU : JointMeas U) (C : ℝ) : JointMeas fun i => damp C (U i) := by
  have hk : Measurable (fun z : ((ι × ℝ × ℝ) × ℝ) × ℝ =>
      heatKernel (z.1.1.2.1-z.1.2) (z.1.1.2.2-z.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  have hb := hk.mul (hU.comp (f:=fun z => (z.1.1.1,z.1.2,z.2)) (by fun_prop))
  have hm := (hb.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have hw : Measurable (fun z : (ι × ℝ × ℝ) × ℝ => Real.exp (-C*(z.1.2.1-z.2))) := by fun_prop
  have hs : MeasurableSet {z : (ι × ℝ × ℝ) × ℝ | z.2 ∈ Ioo 0 z.1.2.1} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd.fst)
  unfold JointMeas damp
  simp_rw [← integral_indicator measurableSet_Ioo]
  exact (((hw.mul hm).indicator hs).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem q_meas (p : Scheme) (hU : JointMeas U) (n : ℕ) :
    JointMeas fun i => q p (U i) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := (measurable_cutoff p.support p.n p.ξ p.γ).comp
      (measurable_snd.snd.prodMk (hU.sub ih))
    exact damp_meas (U:=fun i => src p (U i) (q p (U i) n))
      ((measurable_const.mul ih).add (measurable_const.mul hm)) _

theorem solve_meas (p : Scheme) (hU : JointMeas U) : JointMeas fun i => solve p (U i) :=
  hU.sub (Measurable.iSup (f:=fun n (z : ι × ℝ × ℝ) => q p (U z.1) n z.2.1 z.2.2)
    (q_meas p hU))

end SHEClosed.Actual.Driven
