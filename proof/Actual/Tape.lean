import Actual.Excessive
import Mathlib.Probability.Kernel.MeasurableIntegral
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
abbrev Tape := FiniteMeasure Point
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}

theorem integral_tape {ι : Type*} [MeasurableSpace ι] {f : ι × Point → ℝ}
    {R : ι → Tape} (hR : Measurable R) (hf : Measurable f) :
    Measurable fun i => ∫ z, f (i,z) ∂(R i : Measure Point) := by
  classical
  have hm : Measurable (fun i => (R i : Measure Point)) := measurable_subtypeVal.comp hR
  let K : ℕ → Kernel ι Point := fun n =>
    ⟨fun i => if (R i : Measure Point) univ ≤ n then (R i : Measure Point) else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm)
        measurable_const) hm measurable_const⟩
  have (n : ℕ) : IsFiniteKernel (K n) := by
    refine ⟨n,ENNReal.natCast_lt_top _,fun i => ?_⟩
    change (if (R i : Measure Point) univ ≤ n then (R i : Measure Point) else 0) univ ≤ n
    split <;> simp_all only [FunLike.coe_zero,Pi.zero_apply,zero_le]
  refine measurable_of_tendsto_metrizable (fun n =>
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ:=K n)).measurable)
      (tendsto_pi_nhds.mpr (fun i => ?_))
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (measure_ne_top (R i : Measure Point) univ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hk : K n i = R i := ite_eq_left (hN.le.trans (Nat.cast_le.mpr hn))
  simp [hk]

def strength (p : Scheme) (u : Profile) (z : Point) :=
  cutoff p.A p.n p.ξ p.γ z.2.1 (u z.1 z.2.1) * max z.2.2 0

def forcing (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) (u : Profile) (t x : ℝ) :=
  HeatStart.evolve μ (t+d) x + Limit.shot (M : Measure Point) (strength p u) t x

def iterate (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) : ℕ → Tape → Profile
  | 0 => fun _ _ _ => 0
  | n+1 => fun M => solve p (forcing p μ d M (iterate p μ d n M))

def field (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) (t x : ℝ) :=
  limsup (fun n => iterate p μ d n M t x) atTop

theorem forcing_meas (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ)
    {U : Tape → Profile} (hm : JointMeas U) :
    JointMeas (fun M => forcing p μ d M (U M)) := by
  have hb : Measurable (fun w : (Tape × ℝ × ℝ) × Point =>
      strength p (U w.1.1) w.2) := by
    unfold strength
    apply Measurable.mul _ (measurable_snd.snd.snd.max measurable_const)
    exact (measurable_cutoff p.support p.n p.ξ p.γ).comp
      (f:=fun w : (Tape × ℝ × ℝ) × Point => (w.2.2.1,U w.1.1 w.2.1 w.2.2.1))
      ((by fun_prop : Measurable (fun w : (Tape × ℝ × ℝ) × Point => w.2.2.1)).prodMk
        (hm.comp (f:=fun w : (Tape × ℝ × ℝ) × Point => (w.1.1,(w.2.1:ℝ),w.2.2.1)) (by fun_prop)))
  have hk : Measurable (fun w : (Tape × ℝ × ℝ) × Point =>
      heatKernel (w.1.2.1 - w.2.1) (w.1.2.2 - w.2.2.1)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  have hi := integral_tape (R:=fun z : Tape × ℝ × ℝ => z.1) measurable_fst
    (hk.mul (hb.indicator ((show Measurable (fun w : (Tape × ℝ × ℝ) × Point => w.2.1) by fun_prop) (measurableSet_Ioi (a:=0)))))
  have he : Measurable (fun z : Tape × ℝ × ℝ => HeatStart.evolve μ (z.2.1+d) z.2.2) :=
    joint_heat.comp (f:=fun z : Tape × ℝ × ℝ => (μ,z.2.1+d,z.2.2)) (by fun_prop)
  exact he.add hi

theorem iterate_meas (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (n : ℕ) :
    JointMeas (iterate p μ d n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact solve_meas p (forcing_meas p μ d ih)

theorem field_meas (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) :
    JointMeas (field p μ d) :=
  Measurable.limsup (f:=fun n (z : Tape × ℝ × ℝ) => iterate p μ d n z.1 z.2.1 z.2.2)
    (iterate_meas p μ d)

end SHEClosed.Actual.Driven
