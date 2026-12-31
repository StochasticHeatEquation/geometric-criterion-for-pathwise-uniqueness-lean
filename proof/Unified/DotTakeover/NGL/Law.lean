import Unified.DotTakeover.NG.Certificate
import Unified.DotTakeover.ShapeHeat
import Unified.Theory09.CuspProducts
import Unified.Theory09.Endpoint
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}

def Good (K : ℝ → ℝ → ℝ) := Measurable (Function.uncurry K) ∧ ∀ y z, ‖K y z‖ ≤ 1

def gate (c h x t : ℝ) := x + t / Real.sqrt (c/h)

def lift (c h x : ℝ) (K : ℝ → ℝ → ℝ) (s t : ℝ) :=
  K (gate c h x s) (gate c h x t)

theorem Good.lift (hg : Good K) (c h x : ℝ) : Good (NGL.lift c h x K) := by
  refine ⟨hg.1.comp (show Measurable (fun p : ℝ × ℝ =>
    (gate c h x p.1,gate c h x p.2)) by unfold gate; fun_prop),fun _ _ => hg.2 _ _⟩

theorem gate_eq (hc : 0 < c) (hh : 0 < h) (x y : ℝ) :
    gate c h x (shapeCoordinate c h x y) = y := by
  have hd := Real.sqrt_pos.mpr (div_pos hc hh)
  unfold gate shapeCoordinate
  rw [mul_div_cancel_left₀ _ hd.ne']
  ring

def law (c h k x : ℝ) (ρ : FiniteMeasure ℝ) := weightedLaw c h k x (ρ : Measure ℝ)
def Z (h k x : ℝ) (ρ : FiniteMeasure ℝ) := Gaussian.pair ρ (weight h k x)
def L (c h k x : ℝ) (ρ : FiniteMeasure ℝ) := Gaussian.pair ρ (NG.profile c h k x)
def Q (h k x : ℝ) (K : ℝ → ℝ → ℝ) (ρ : FiniteMeasure ℝ) :=
  squarePair (weightedKernel h k x K) ρ
def cross (c h k x : ℝ) (K : ℝ → ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) :=
  let ν := law c h k x ρ
  let H := lift c h x K
  let u := shapeCoordinate c h x y
  lin ν (fun t => H t u) + lin ν (H u)

theorem law_mass (hh : 0 < h) (c k x : ℝ) (ρ : FiniteMeasure ℝ) :
    mass (law c h k x ρ) = Z h k x ρ := weightedLaw_mass c h k x hh ρ

theorem law_lin (hh : 0 < h) (c k x : ℝ) (ρ : FiniteMeasure ℝ) :
    lin (law c h k x ρ) originalG = L c h k x ρ := weightedLaw_lin c h k x hh ρ originalG_meas

theorem weighted_integrable (hh : 0 < h) (k x : ℝ) (hg : Good K) (ρ : FiniteMeasure ℝ) :
    Integrable (Function.uncurry (weightedKernel h k x K)) ((ρ : Measure ℝ).prod (ρ : Measure ℝ)) := by
  obtain ⟨A,hA,hw⟩ := (weight_jet hh k x).2.2
  have hm := weight_measurable hh k x
  have hm' : Measurable (Function.uncurry (weightedKernel h k x K)) :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul hg.1
  refine Integrable.of_bound hm'.aestronglyMeasurable (A*A) ?_
  filter_upwards with p
  simp only [Function.uncurry,weightedKernel,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hg.2 _ _)).trans
    (mul_le_mul (hw _).1 (hw _).1 (norm_nonneg _) hA)

theorem law_quad (hh : 0 < h) (k x : ℝ) (c : ℝ)
    {J : ℝ → ℝ → ℝ} (hj : Good J)
    (he : ∀ y z, J (shapeCoordinate c h x y) (shapeCoordinate c h x z) = K y z)
    (hg : Good K) (ρ : FiniteMeasure ℝ) :
    quad (law c h k x ρ) J = Q h k x K ρ := by
  unfold law Q squarePair
  rw [weightedLaw_quad c h k x hh _ hj.1]
  change _ = ∫ p, Function.uncurry (weightedKernel h k x K) p
    ∂(ρ : Measure ℝ).prod (ρ : Measure ℝ)
  rw [integral_prod _ (weighted_integrable hh k x hg ρ)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [he,Function.uncurry,weightedKernel,mul_assoc]

theorem lift_quad (hc : 0 < c) (hh : 0 < h) (k x : ℝ) (hg : Good K) (ρ : FiniteMeasure ℝ) :
    quad (law c h k x ρ) (lift c h x K) = Q h k x K ρ :=
  law_quad hh k x c (hg.lift c h x) (fun y z => by simp only [lift,gate_eq hc hh]) hg ρ

theorem law_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] (hz : mass ν = 0) : ν = 0 := by
  have hm : ν univ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right
    (measure_ne_top _ _)
  exact Measure.measure_univ_eq_zero.mp hm

theorem law_value (hh : 0 < h) (k x c : ℝ) (B : ℝ → ℝ)
    {J : ℝ → ℝ → ℝ} (hj : Good J)
    (he : ∀ y z, J (shapeCoordinate c h x y) (shapeCoordinate c h x z) = K y z)
    (hg : Good K) (ρ : FiniteMeasure ℝ) (i : Fin 4) :
    shapeTests B originalG J (law c h k x ρ) i = NG.shapeValue B i c h k x K ρ := by
  have : IsFiniteMeasure (law c h k x ρ) := weightedLaw_finite c h k x hh _
  have e : shapeTests B originalG J (law c h k x ρ) =
      coordinateTests B (mass (law c h k x ρ)) (lin (law c h k x ρ) originalG)
        (quad (law c h k x ρ) J) := by
    rcases eq_or_lt_of_le (show 0 ≤ mass (law c h k x ρ) from measureReal_nonneg) with hz|hz
    · rw [law_eq_zero hz.symm]
      simp [shapeTests,mass,coordinateTests,lin,quad]
      funext j; fin_cases j <;> simp
    exact shapeTests_eq_coordinates _ _ _ _ hz
  rw [e,law_mass hh,law_lin hh,law_quad hh k x c hj he hg]
  rfl

end Unified.NGL
