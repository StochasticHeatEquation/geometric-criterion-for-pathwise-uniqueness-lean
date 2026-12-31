import Unified.Theory12.CellTest
import KilledCellV8

/-! Cell evaluation for continuum-decreasing-correlation-proof. The convention
for arbitrary real vectors is the positive part. On solution vectors the
measure is exactly the original piecewise constant density, zero off the box. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

abbrev State := FiniteMeasure ℝ
abbrev Vector (n : ℕ) := sites n → ℝ
def mass (n : ℕ) (μ : State) (i : sites n) := μ.toMeasure.real (tile n i.val)
def average (n : ℕ) (g : ℝ →ᵇ ℝ) (i : sites n) := avg n g i.val
def pair (n : ℕ) (f x y : Vector n) := (1/(n:ℝ)) * ∑ i, f i * (x i - y i)
def decrease (ψ : State → ℝ) : Prop :=
  ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure → ψ ν ≤ ψ μ

variable {n : ℕ} {g : ℝ →ᵇ ℝ}

theorem mass_nonneg (n : ℕ) (μ : State) (i : sites n) : 0 ≤ mass n μ i :=
  measureReal_nonneg

theorem mass_add (n : ℕ) (μ ν : State) (i : sites n) :
    mass n (μ+ν) i = mass n μ i + mass n ν i :=
  measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)

theorem seed_add_mass (n : ℕ) (μ ν : State) (i : sites n) :
    seed n (μ+ν : State) i = (mass n μ i + mass n ν i) / (1/(n:ℝ)) := by
  rw [← mass_add]
  rfl

theorem seed_mono_mass (n : ℕ) (μ ν : State) (i : sites n) :
    seed n μ i ≤ seed n (μ+ν : State) i := by
  rw [seed_add_mass]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mass_nonneg n ν i)) (by positivity)

theorem average_nonneg (n : ℕ) (hg : ∀ z, 0 ≤ g z) (i : sites n) :
    0 ≤ average n g i :=
  div_nonneg (integral_nonneg hg) (by positivity)

theorem average_bounded (hn : 0 < n) (g : ℝ →ᵇ ℝ) (i : sites n) :
    ‖average n g i‖ ≤ ‖g‖ := by
  have hl : 0 < (1/(n:ℝ)) := by positivity
  unfold average avg
  rw [norm_div, Real.norm_of_nonneg hl.le, div_le_iff₀ hl, ← tile_length hn i.val]
  exact norm_setIntegral_le_of_norm_le_const (μ := volume) (s := tile n i.val)
    (by unfold tile; finiteness)
    (fun x _ => g.norm_coe_le_norm x)

theorem cellMeasure_mono (hn : 0 < n) {x y : Vector n} (h : x ≤ y) :
    (cellMeasure hn x).toMeasure ≤ (cellMeasure hn y).toMeasure := by
  apply withDensity_mono
  refine ae_of_all _ fun z => ENNReal.ofReal_le_ofReal ?_
  simp only [stair, zeroOutside]
  split
  · exact h _
  · exact le_rfl

theorem cellMeasure_clip (hn : 0 < n) (x : Vector n) :
    cellMeasure hn x = cellMeasure hn (fun i => max (x i) 0) := by
  apply FiniteMeasure.toMeasure_injective
  unfold cellMeasure
  simp only [FiniteMeasure.toMeasure_mk]
  congr 1
  funext z
  simp only [stair, zeroOutside]
  split <;> simp [ENNReal.ofReal_max]

theorem cellMeasure_continuous (hn : 0 < n) : Continuous (cellMeasure hn) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  change Continuous (fun x => observe f (cellMeasure hn x))
  have h (x : Vector n) : observe f (cellMeasure hn x) =
      ∑ i : sites n, (∫ z in tile n i.val, f z) * max (x i) 0 := by
    rw [cellMeasure_clip hn x]
    exact observe_cell hn _ (fun i => le_max_right _ _) f
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).max continuous_const)

theorem cellMeasure_test (hn : 0 < n) (ψ : State →ᵇ ℝ) (hd : decrease ψ) :
    Measurable (fun y => ψ (cellMeasure hn y)) ∧
    (∀ y, ‖ψ (cellMeasure hn y)‖ ≤ ‖ψ‖) ∧
    Antitone (fun y => ψ (cellMeasure hn y)) :=
  ⟨(ψ.continuous.comp (cellMeasure_continuous hn)).measurable,
    fun _ => ψ.norm_coe_le_norm _, fun _ _ h => hd _ _ (cellMeasure_mono hn h)⟩

theorem pair_eq (hn : 0 < n) (g : ℝ →ᵇ ℝ) {x y : Vector n}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    pair n (average n g) x y = increment g (cellMeasure hn x) (cellMeasure hn y) := by
  change _ = observe g (cellMeasure hn x) - observe g (cellMeasure hn y)
  rw [observe_cell hn x hx, observe_cell hn y hy, ← Finset.sum_sub_distrib, pair,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold average avg
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 1/(n:ℝ) ≠ 0), mul_sub]

theorem pair_nonneg {f x y : Vector n} (hf : ∀ i, 0 ≤ f i) (ho : y ≤ x) :
    0 ≤ pair n f x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hf i) (sub_nonneg.mpr (ho i)))

theorem heat_read (ν : State) {t : ℝ} (ht : 0 < t) (g : ℝ →ᵇ ℝ) :
    (∀ n, 2 ≤ n → (∑ i : sites n, mass n ν i * (semigroup n t *ᵥ average n g) i) =
      ∫ y, ∫ x, oriented false n t x y * g x ∂volume ∂ν.toMeasure) ∧
    Tendsto (fun n => ∑ i : sites (n+2),
      mass (n+2) ν i * (semigroup (n+2) t *ᵥ average (n+2) g) i) atTop
      (𝓝 (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν.toMeasure)) :=
  ⟨fun _ hn => factor_integral ν.toMeasure (by omega) ht g,
    (factor_limit ν.toMeasure ht g).comp (tendsto_add_atTop_nat 2)⟩

end Unified.Theory12.ContinuumDC
