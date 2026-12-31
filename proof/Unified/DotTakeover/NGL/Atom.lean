import Unified.DotTakeover.NGL.Law
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}

theorem law_bound (hc : 0 < c) (hh : 0 < h) (k x : ℝ) (hg : Good K)
    (ρ : FiniteMeasure ℝ) (y : ℝ) :
    |L c h k x ρ| ≤ Z h k x ρ ∧ |Q h k x K ρ| ≤ (Z h k x ρ)^2 ∧
      |cross c h k x K ρ y| ≤ 2*Z h k x ρ := by
  let ν := law c h k x ρ
  have : IsFiniteMeasure ν := weightedLaw_finite c h k x hh _
  rw [← law_mass hh c,← law_lin hh,← lift_quad hc hh k x hg]
  have hu := (hg.lift c h x).2
  refine ⟨lin_unit_bound ν originalG_bound,quad_unit_bound ν hu,?_⟩
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add
    (lin_unit_bound ν (fun t => hu t _)) (lin_unit_bound ν (hu _)))

theorem atom_eq (hc : 0 < c) (hh : 0 < h) (hg : Good K)
    (hz : 0 < Z h k x ρ) (B : ℝ → ℝ) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) (i : Fin 4) :
    NG.shapeValue B i c h k x K (NG.move ρ y b) =
      atomCurve B (Z h k x ρ) (L c h k x ρ) (Q h k x K ρ)
        (originalG (shapeCoordinate c h x y)) (cross c h k x K ρ y)
        (K y y) (weight h k x y * b) i := by
  let ν := law c h k x ρ
  have : IsFiniteMeasure ν := weightedLaw_finite c h k x hh _
  let J := lift c h x K
  have hj : Good J := hg.lift c h x
  have he (a b) : J (shapeCoordinate c h x a) (shapeCoordinate c h x b) = K a b := by
    simp only [J,lift,gate_eq hc hh]
  have hm : 0 < mass ν := by rwa [law_mass hh]
  have hi : Integrable originalG ν :=
    Integrable.of_bound originalG_meas.aestronglyMeasurable 1
      (Eventually.of_forall originalG_bound)
  have hw : 0 ≤ weight h k x y*b := mul_nonneg (weight_nonneg hh k x y) hb
  have hmove : law c h k x (NG.move ρ y b) =
      ν + atom (weight h k x y*b) (shapeCoordinate c h x y) :=
    weightedLaw_atom c h k x y hh hb ρ
  rw [← law_value hh k x c B hj he hg, hmove,shapeTests_atom ν hm B hi hj.1 hj.2 _ hw]
  have hquad : quad ν J = Q h k x K ρ := lift_quad hc hh k x hg ρ
  have hlin : lin ν originalG = L c h k x ρ := law_lin hh c k x ρ
  have hz' : mass ν = Z h k x ρ := law_mass hh c k x ρ
  rw [hz',hquad,hlin,he]
  simp only [atomCurve,cross,mul_add,add_assoc,ν,J]

theorem atom_second (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (hc : 0 < c) (hh : 0 < h) (hg : Good K)
    (hz : 0 < Z h k x ρ) (y : ℝ) (i : Fin 4) :
    let B := Bsharp x₀ β p
    NG.rightSecond (NG.shapeValue B i c h k x K) ρ y =
      (weight h k x y)^2 * curveSecond B (Z h k x ρ) (L c h k x ρ) (Q h k x K ρ)
        (originalG (shapeCoordinate c h x y)) (cross c h k x K ρ y) (K y y) 0 i := by
  intro B
  let w := weight h k x y
  let z := Z h k x ρ
  let l := L c h k x ρ
  let q := Q h k x K ρ
  let g := originalG (shapeCoordinate c h x y)
  let s := cross c h k x K ρ y
  let f := fun t => atomCurve B z l q g s (K y y) t i
  let V := fun b => NG.shapeValue B i c h k x K (NG.move ρ y b)
  have hw (t : ℝ) : HasDerivAt (fun b => w*b) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  have hd (t : ℝ) (ht : 0 ≤ t) : derivWithin V (Ici 0) t = deriv f (w*t)*w := by
    have h₁ : DifferentiableAt ℝ f (w*t) := (Bsharp_curve_first hx hβ p (z := z)
      (L := l) (Q := q) (g := g) (S := s) (k := K y y)
      (add_pos_of_pos_of_nonneg hz (mul_nonneg (weight_nonneg hh k x y) ht)) i).differentiableAt
    exact (((h₁.hasDerivAt.comp (h := fun b => w*b) t (hw t))).hasDerivWithinAt.congr
      (fun b hb => atom_eq hc hh hg hz B y hb i) (atom_eq hc hh hg hz B y ht i)).derivWithin
        (uniqueDiffOn_Ici 0 t ht)
  have h₂ : HasDerivAt (deriv f) (curveSecond B z l q g s (K y y) 0 i) (w*0) := by
    rw [mul_zero]
    exact Bsharp_curve_second hx hβ p (by simpa only [add_zero] using hz) i
  have h₃ : HasDerivAt (fun t => deriv f (w*t)*w)
      (w^2 * curveSecond B z l q g s (K y y) 0 i) 0 := by
    convert (h₂.comp (h := fun b => w*b) 0 (hw 0)).mul_const w using 1
    · ext t; simp [mul_comm]
    ring
  exact (h₃.hasDerivWithinAt.congr (fun t ht => hd t ht) (hd 0 le_rfl)).derivWithin
    (uniqueDiffWithinAt_Ici 0)

#print axioms atom_second
end Unified.NGL
