import Unified.Local16.StrongOrderActual
import Unified.Local16.RegBoundsActual
import Unified.Local16.RealProjection
import Unified.Local16.MassBias
import Unified.FlowMeasurable
import Mathlib.MeasureTheory.Measure.Sub

/- The window variables are evaluated on the same ordered pair, not on
independent draws from the one-start laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16

abbrev State := FiniteMeasure ℝ
def ball (x r : ℝ) := Ioo (x-r) (x+r)
def mass (B : Set ℝ) (μ : State) := μ.toMeasure.real B
def total (μ : State) := mass univ μ
def heat (h x : ℝ) (μ : State) := HeatStart.evolve μ h x
def diff (B : Set ℝ) (U V : State) := mass B U - mass B V
def delta (U V : State) : State := ⟨U.toMeasure - V.toMeasure, inferInstance⟩

theorem meas_mass {B : Set ℝ} (hb : MeasurableSet B) : Measurable (mass B) :=
  ((Measure.measurable_coe hb).comp measurable_subtypeVal).ennreal_toReal

theorem meas_heat (h x : ℝ) : Measurable (heat h x) :=
  Absorption.joint_heat.comp (measurable_id.prodMk (measurable_const (a := (h,x))))

theorem delta_eq {U V : State} (ho : V.toMeasure ≤ U.toMeasure) :
    U.toMeasure = (delta U V).toMeasure + V.toMeasure :=
  (Measure.sub_add_cancel_of_le ho).symm

theorem diff_eq {U V : State} (ho : V.toMeasure ≤ U.toMeasure) (B : Set ℝ) :
    diff B U V = mass B (delta U V) := by
  unfold diff mass
  rw [delta_eq ho, measureReal_add_apply, add_sub_cancel_right]

theorem diff_bounds {U V : State} (ho : V.toMeasure ≤ U.toMeasure) (B : Set ℝ) :
    0 ≤ diff B U V ∧ diff B U V ≤ total U - total V := by
  change 0 ≤ diff B U V ∧ diff B U V ≤ diff univ U V
  rw [diff_eq ho, diff_eq ho]
  exact ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩

theorem diff_mono {U V : State} (ho : V.toMeasure ≤ U.toMeasure)
    {B D : Set ℝ} (h : B ⊆ D) : diff B U V ≤ diff D U V := by
  rw [diff_eq ho, diff_eq ho]
  exact measureReal_mono h

theorem heat_bounds {U V : State} (ho : V.toMeasure ≤ U.toMeasure)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ heat h x U - heat h x V ∧
    heat h x U - heat h x V ≤ heatKernel h 0 * (total U - total V) := by
  refine ⟨sub_nonneg.mpr (HeatStart.mono V ho hh x), ?_⟩
  have e : heat h x U - heat h x V = heat h x (delta U V) := by
    unfold heat HeatStart.evolve
    rw [delta_eq ho, integral_add_measure (HeatStart.slice_integrable _ hh x)
      (HeatStart.slice_integrable _ hh x), add_sub_cancel_right]
  change _ ≤ heatKernel h 0 * diff univ U V
  rw [e, diff_eq ho]
  refine (integral_mono (HeatStart.slice_integrable (delta U V) hh x)
    (integrable_const (heatKernel h 0)) (fun _ => heatKernel_le_at_zero hh _)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]
  rfl

theorem total_add (μ ν : State) : total (μ+ν) = total μ + total ν := by
  change (μ.toMeasure + ν.toMeasure).real univ = _
  unfold total mass
  rw [measureReal_add_apply]

theorem total_zero {ν : State} (h : total ν = 0) : ν = 0 := by
  have hh : ν.toMeasure univ = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν.toMeasure univ)]
    change ENNReal.ofReal (total ν) = 0
    rw [h, ENNReal.ofReal_zero]
  exact Subtype.ext (Measure.measure_univ_eq_zero.mp hh)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {z : ℝ}

def M (X Y : Paths.Process Ω) (s : ℝ≥0) (ω : Ω) := total (X s ω) - total (Y s ω)
def Z (X Y : Paths.Process Ω) (s : ℝ≥0) (B : Set ℝ) (ω : Ω) := diff B (X s ω) (Y s ω)
def piB (X Y : Paths.Process Ω) (s : ℝ≥0) (B : Set ℝ) (ω : Ω) :=
  Z X Y s B ω / M X Y s ω

structure Pair (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (z : ℝ) : Prop where
  ax : Adapted F X
  ay : Adapted F Y
  cx : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω)
  cy : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)
  ord : ∀ᵐ ω ∂P, ∀ s, (Y s ω).toMeasure ≤ (X s ω).toMeasure
  mart : Martingale (M X Y) F P
  init : ∀ᵐ ω ∂P, M X Y 0 ω = z

omit [IsProbabilityMeasure P] in
theorem Pair.nonneg (p : Pair P F X Y z) : ∀ᵐ ω ∂P, ∀ s, 0 ≤ M X Y s ω :=
  p.ord.mono fun _ h s => (diff_bounds (h s) univ).1

theorem Pair.mean (p : Pair P F X Y z) (s : ℝ≥0) :
    (∫ ω, M X Y s ω ∂P) = z := by
  have h := p.mart.setIntegral_eq (show 0 ≤ s from bot_le) (s:=univ) MeasurableSet.univ
  have e : M X Y 0 =ᵐ[P] fun _ => z := p.init
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae e] at h
  simpa using h.symm

omit [IsProbabilityMeasure P] in
theorem Pair.measZ (p : Pair P F X Y z) (s : ℝ≥0) {B : Set ℝ}
    (hb : MeasurableSet B) : Measurable[F s] (Z X Y s B) :=
  ((meas_mass hb).comp (p.ax s)).sub ((meas_mass hb).comp (p.ay s))

omit [IsProbabilityMeasure P] in
theorem Pair.intZ (p : Pair P F X Y z) (s : ℝ≥0) {B : Set ℝ}
    (hb : MeasurableSet B) : Integrable (Z X Y s B) P := by
  refine (p.mart.integrable s).mono'
    ((p.measZ s hb).mono (F.le s) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.ord] with ω hw
  have h : 0 ≤ Z X Y s B ω ∧ Z X Y s B ω ≤ M X Y s ω := diff_bounds (hw s) B
  rw [Real.norm_of_nonneg h.1]
  exact h.2

section Original
variable [F.IsComplete P] [F.IsRightContinuous]
  {a γ : ℝ} {μ ν : State} {u v : Paths.Field Ω}
  {L : ClockRoot.Driver P F a} {b : Strong.Fixed a}

/-- L is exactly one original Gaussian W or one marked Poisson N. -/
theorem pair_of_paths (x : SchemePath L b.scheme γ (μ+ν) X u)
    (y : SchemePath L b.scheme γ μ Y v) : Pair P F X Y (total ν) := by
  have dx := (Strong.path_equation x).2.1
  have dy := (Strong.path_equation y).2.1
  have ord : μ.toMeasure ≤ (μ+ν).toMeasure := by
    change μ.toMeasure ≤ μ.toMeasure + ν.toMeasure
    exact Measure.le_add_right le_rfl
  have mx := (regularized_bounds x (le_refl _)).1.heat.martingale
  have my := (regularized_bounds y (le_refl _)).1.heat.martingale
  refine ⟨dx.adapted, dy.adapted, dx.cadlag, dy.cadlag,
    Strong.pathwise_order (b:=b) y x ord, mx.sub my, ?_⟩
  filter_upwards [dx.initial, dy.initial] with ω hx hy
  rw [M, hx, hy, total_add, add_sub_cancel_left]

theorem identical_zero (x : SchemePath L b.scheme γ (μ+ν) X u)
    (y : SchemePath L b.scheme γ μ Y v) (hz : total ν = 0) :
    ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω := by
  have hn := total_zero hz
  rw [hn,add_zero] at x
  filter_upwards [Strong.pathwise_order (b:=b) x y le_rfl,
    Strong.pathwise_order (b:=b) y x le_rfl] with ω h k s
  exact Subtype.ext (le_antisymm (h s) (k s))

end Original
end Unified.VisitPair
