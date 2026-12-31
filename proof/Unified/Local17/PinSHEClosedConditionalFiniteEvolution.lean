/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/FiniteEvolution.lean. -/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Pathwise finite evolution on a bounded horizon, parametrized by positive
gaps between successive active marks. No inference about the law of the marks. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace G17Closed.Conditional.Finite
noncomputable section

abbrev State := FiniteMeasure ℝ

def slice (f : ℝ → ℝ) (hi : Integrable f) (hp : ∀ y, 0 ≤ f y) : State :=
  ⟨volume.withDensity (fun y => ENNReal.ofReal (f y)),
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
      exact ENNReal.ofReal_ne_top)⟩

theorem slice_mass (f : ℝ → ℝ) (hi : Integrable f) (hp : ∀ y, 0 ≤ f y) :
    (slice f hi hp).toMeasure.real univ = ∫ y, f y := by
  change (volume.withDensity _).real _ = _
  rw [Measure.real_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp)]

structure Evolution where
  w : State → ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  cap : ℝ
  pos : ∀ μ h, 0 < h → ∀ y, 0 ≤ w μ h y
  integrable : ∀ μ h, 0 < h → Integrable (w μ h)
  contract : ∀ μ h, 0 < h → (∫ y, w μ h y) ≤ μ.toMeasure.real univ
  ordered : ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure →
    ∀ h, 0 < h → ∀ y, w μ h y ≤ w ν h y
  bounds : ∀ y r, b y r ∈ Icc 0 cap
  increasing : ∀ y, Monotone (b y)

structure Mark where
  gap : ℝ
  space : ℝ
  size : ℝ
  positive : 0 < gap
  nonneg : 0 ≤ size

namespace Evolution
variable (e : Evolution)

def before (μ : State) (m : Mark) :=
  slice (e.w μ m.gap) (e.integrable μ _ m.positive) (e.pos μ _ m.positive)

def jump (μ : State) (m : Mark) : ℝ≥0 :=
  ⟨m.size * e.b m.space (e.w μ m.gap m.space), mul_nonneg m.nonneg (e.bounds _ _).1⟩

def atom (x : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

def update (μ : State) (m : Mark) : State :=
  e.before μ m + e.jump μ m • atom m.space

theorem update_apply (μ : State) (m : Mark) (S : Set ℝ) :
    (e.update μ m).toMeasure S = (e.before μ m).toMeasure S +
      (e.jump μ m : ℝ≥0∞) * Measure.dirac m.space S := by
  unfold update
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, add_apply, smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rfl

theorem update_order {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure) (m : Mark) :
    (e.update μ m).toMeasure ≤ (e.update ν m).toMeasure := by
  have hw := e.ordered μ ν h _ m.positive
  have hb : (e.before μ m).toMeasure ≤ (e.before ν m).toMeasure :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (hw y))
  have hj : e.jump μ m ≤ e.jump ν m :=
    mul_le_mul_of_nonneg_left (e.increasing _ (hw m.space)) m.nonneg
  intro S
  rw [update_apply, update_apply]
  exact add_le_add (hb S) (mul_le_mul_left (ENNReal.coe_le_coe.mpr hj) _)

theorem update_mass (μ : State) (m : Mark) :
    (e.update μ m).toMeasure.real univ ≤ μ.toMeasure.real univ + m.size * e.cap := by
  rw [Measure.real_def, update_apply, Measure.dirac_apply_of_mem (mem_univ _), mul_one,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (e.bounds _ _).2 m.nonneg)
  exact (slice_mass _ (e.integrable μ _ m.positive) (e.pos μ _ m.positive)).le.trans
    (e.contract μ _ m.positive)

def run (μ : State) (ms : List Mark) := ms.foldl e.update μ

/-- At a mark time the density is the pre-addition density. -/
def observe (μ : State) (t y : ℝ) : List Mark → ℝ
  | [] => e.w μ t y
  | m :: ms => if t ≤ m.gap then e.w μ t y else
      observe (e.update μ m) (t - m.gap) y ms

theorem run_order {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure) (ms : List Mark) :
    (e.run μ ms).toMeasure ≤ (e.run ν ms).toMeasure := by
  induction ms generalizing μ ν with
  | nil => exact h
  | cons m ms ih => exact ih (e.update_order h m)

theorem run_mass (μ : State) (ms : List Mark) :
    (e.run μ ms).toMeasure.real univ ≤ μ.toMeasure.real univ +
      (ms.map fun m => m.size * e.cap).sum := by
  induction ms generalizing μ with
  | nil => simp [run]
  | cons m ms ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact (ih (e.update μ m)).trans (add_le_add_left (e.update_mass μ m) _)

theorem observe_order {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure)
    {t : ℝ} (ht : 0 < t) (y : ℝ) (ms : List Mark) :
    e.observe μ t y ms ≤ e.observe ν t y ms := by
  induction ms generalizing μ ν t with
  | nil => exact e.ordered μ ν h t ht y
  | cons m ms ih =>
    simp only [observe]
    split
    · exact e.ordered μ ν h t ht y
    · exact ih (e.update_order h m) (sub_pos.mpr (lt_of_not_ge ‹_›))

end Evolution
end
end G17Closed.Conditional.Finite
