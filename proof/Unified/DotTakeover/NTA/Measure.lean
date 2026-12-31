import Unified.Theory09.Gaussian
import Unified.HeatStart

/-!
The state is an arbitrary finite nonnegative Borel measure on ℝ.
The numerator and denominator always use the same state. In particular,
the inserted state is used on both copies of the product measure.
-/
noncomputable section
open Set Filter Topology MeasureTheory SheTheorem
open scoped ContDiff
namespace Unified.NTA
open Theory09

def heat (h x y : ℝ) := heatKernel h (x-y)

theorem heat_eq (h x : ℝ) : heat h x = MildKernel.φ h x 0 := by
  funext y
  simp only [heat, MildKernel.φ, sub_zero]

theorem heat_smooth (h x : ℝ) : ContDiff ℝ ∞ (heat h x) := by
  rw [heat_eq]
  exact MildKernel.smooth h x 0

variable {h : ℝ} {G : ℝ → ℝ → ℝ}

theorem heat_int (hh : 0 < h) (x : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (heat h x) μ :=
  HeatStart.slice_integrable ⟨μ, inferInstance⟩ hh x

theorem heat_mass_pos (hh : 0 < h) (x : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) : 0 < ∫ t, heat h x t ∂μ := by
  have hs : Function.support (heat h x) = univ := by
    ext y
    simp [heat, (heatKernel_pos hh _).ne']
  rw [integral_pos_iff_support_of_nonneg (f := heat h x) (fun _ => heatKernel_nonneg _ _)
    (heat_int hh x μ), hs]
  exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr hμ)

def inserted (μ : Measure ℝ) (b y : ℝ) :=
  μ + ENNReal.ofReal b • Measure.dirac y

theorem inserted_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (b y : ℝ) :
    IsFiniteMeasure (inserted μ b y) := by
  let _ : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac y) :=
    (Measure.dirac y).smul_finite ENNReal.ofReal_ne_top
  unfold inserted
  infer_instance

theorem inserted_mass (hh : 0 < h) (x : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (b y : ℝ) (hb : 0 ≤ b) :
    (∫ t, heat h x t ∂inserted μ b y) = (∫ t, heat h x t ∂μ) + b * heat h x y := by
  let _ : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac y) :=
    (Measure.dirac y).smul_finite ENNReal.ofReal_ne_top
  unfold inserted
  rw [integral_add_measure (heat_int hh x μ)
    (heat_int hh x (ENNReal.ofReal b • Measure.dirac y)),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hb, smul_eq_mul]

def weighted (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  w p.1 * w p.2 * G p.1 p.2

def pairing (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (μ : Measure ℝ) :=
  (∫ p, weighted w G p ∂μ.prod μ) / (∫ t, w t ∂μ)^2

structure AtState (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (μ : Measure ℝ) : Prop where
  positive : 0 < ∫ t, w t ∂μ
  integrable : Integrable (weighted w G) (μ.prod μ)
  bound : |pairing w G μ| ≤ 1

theorem at_state (hh : 0 < h) (x : ℝ) (hs : SmoothSum G)
    (hb : ∀ u v, |G u v| ≤ 1) (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    AtState (heat h x) G μ := by
  have hw := heat_int hh x μ
  refine ⟨heat_mass_pos hh x μ hμ, ?_,
    normalized_pairing_unit hw (fun _ => heatKernel_nonneg _ _) hb⟩
  refine (hw.mul_prod hw).norm.mono'
    ((hw.mul_prod hw).aestronglyMeasurable.mul hs.cont.aestronglyMeasurable) ?_
  filter_upwards with p
  unfold weighted
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).le.trans (hb _ _))

theorem after_insertion (hh : 0 < h) (x : ℝ) (hs : SmoothSum G)
    (hu : ∀ u v, |G u v| ≤ 1) (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (b y : ℝ) (hb : 0 ≤ b) :
    (∫ t, heat h x t ∂inserted μ b y) = (∫ t, heat h x t ∂μ) + b * heat h x y ∧
    AtState (heat h x) G (inserted μ b y) := by
  let _ := inserted_finite μ b y
  have hm := inserted_mass hh x μ b y hb
  have hp : 0 < ∫ t, heat h x t ∂inserted μ b y := by
    rw [hm]
    exact add_pos_of_pos_of_nonneg (heat_mass_pos hh x μ hμ)
      (mul_nonneg hb (heatKernel_nonneg _ _))
  have hn : inserted μ b y ≠ 0 := by
    intro hz
    rw [hz, integral_zero_measure] at hp
    exact lt_irrefl _ hp
  exact ⟨hm, at_state hh x hs hu _ hn⟩

end Unified.NTA
