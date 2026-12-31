import CellExpectation
import RectangularSign
import GridMeans

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def latticeModel (hn : 0 < n) (e : sites n → ℝ) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) : Model (sites n) where
  l := 1 / n
  hl := by positivity
  e := e
  binary := he
  b := sigma0 ξ γ
  mono := by
    intro x y hxy
    unfold sigma0
    exact sub_le_sub (Real.rpow_le_rpow
      (add_nonneg (le_max_left _ _) hξ.le) (add_le_add (max_le_max le_rfl hxy) le_rfl) hg) le_rfl
  lip := ⟨_,sigma0_lipschitz hξ hg hg'⟩
  nonneg := sigma0_nonneg hξ hg
  zero := sigma0_zero ξ γ

def whiteModel (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :=
  latticeModel hn 1 (fun _ => Or.inr rfl) hξ hg hg'

theorem zone_tile (hn : 0 < n) (e : sites n → ℝ) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (i : sites n) :
    zone (latticeModel hn e he hξ hg hg') i = tile n i.val := by
  simp [zone,latticeModel,tile,div_eq_mul_inv]

variable [F.IsComplete P] [F.IsRightContinuous] {α : ℝ}

theorem driver_rectangles (d : CellDriver P F α) (M : Model (sites n))
    {x₀ : State (sites n)} {Y : ℝ≥0 → Ω → State (sites n)} (hp : 0 ≤ x₀)
    (hy : cellEquation d M x₀ Y) (t : ℝ) :
    RectSign P (drivingPast d) t (fun a b i => rectangleNoise d M i a b) (Y t.toNNReal) := by
  intro q φ hm ha hn hb
  obtain ⟨C,hC⟩ := q.bd
  obtain ⟨K,hK⟩ := hb
  have hD : ∀ᵐ ω ∂P, q.D ω ∈ Icc 0 (max 0 C) :=
    ae_of_all _ fun ω => ⟨q.nn ω,(hC ω).trans (le_max_right _ _)⟩
  exact (cell_noise_sign_expectation d M q.i q.lt q.stop (le_max_left _ _) hD q.past
    hm ha (K := K) (fun y => by rw [Real.norm_of_nonneg (hn y)]; exact hK y) hp hy).2

theorem driver_cell_sign {ν : Measure ℝ} (d : CellDriver P F α) (M : Model (sites n))
    {x₀ : State (sites n)} {Y : ℝ≥0 → Ω → State (sites n)} (hp : 0 ≤ x₀)
    (hy : cellEquation d M x₀ Y) (t : ℝ) {X : Ω → State (sites n)}
    (ha : RectApprox P (drivingPast d) t (fun a b i => rectangleNoise d M i a b)
      (fun i => ν.real (tile n i.val)) X (Y t.toNNReal)) :
    CellSign P ν t X (Y t.toNNReal) :=
  cell_law_of_rectangles (cell_measurable d M hy _) (driver_rectangles d M hp hy t) ha

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.zone_tile
#print axioms Unified.Theory12.DC30.zone_tile
#check Unified.Theory12.DC30.driver_rectangles
#print axioms Unified.Theory12.DC30.driver_rectangles
#check Unified.Theory12.DC30.driver_cell_sign
#print axioms Unified.Theory12.DC30.driver_cell_sign
