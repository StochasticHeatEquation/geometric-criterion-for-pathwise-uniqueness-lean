import Unified.DotTakeover.NGL.Convergence
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}

theorem four_bound {B : ℝ → ℝ} {M z l q : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ M)
    (hb : ∀ r, 0 ≤ r → |B r| ≤ M) (hl : |l| ≤ z) (hq : |q| ≤ z^2) (i : Fin 4) :
    |coordinateTests B z l q i| ≤ M*z := by
  fin_cases i <;> simp only [coordinateTests] <;> simp
  · rw [abs_of_nonneg hz,mul_comm]; exact mul_le_mul_of_nonneg_right (hb z hz) hz
  · exact mul_le_mul (hb z hz) hl (abs_nonneg _) hm
  · rcases hz.eq_or_lt with he|he
    · simp [← he]
    rw [abs_div,abs_mul,abs_of_nonneg hz,div_le_iff₀ he,mul_assoc,← sq]
    exact mul_le_mul (hb z hz) hq (abs_nonneg _) hm
  · have ht : ‖∫ r in (0:ℝ)..z, B r‖ ≤ M * |z-(0:ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le hz] at hr
      exact hb r hr.1.le
    simpa [Real.norm_eq_abs,abs_of_nonneg hz] using ht

theorem mass_bound (hh : 0 < h) (k x : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ (∀ y, |weight h k x y| ≤ W) ∧
      ∀ ρ : FiniteMeasure ℝ, 0 ≤ Z h k x ρ ∧ Z h k x ρ ≤ W * ρ.mass := by
  obtain ⟨W,hW,hw⟩ := (weight_jet hh k x).2.2
  refine ⟨W,hW,fun y => (hw y).1,fun ρ => ⟨integral_nonneg (weight_nonneg hh k x),?_⟩⟩
  exact (le_abs_self _).trans (Clock.pairing_bound (g := weight h k x) (fun y => (hw y).1) ρ)

theorem value_bound (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (hc : 0 < c) (hh : 0 < h) (k x : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K, Good K → ∀ (ρ : FiniteMeasure ℝ) (i : Fin 4),
      ‖NG.shapeValue (Bsharp x₀ β p) i c h k x K ρ‖ ≤ D*ρ.mass := by
  let B := Bsharp x₀ β p
  obtain ⟨_,_,_,M,hM,hB⟩ := Bsharp_regular hx hβ p
  obtain ⟨W,hW,_,hw⟩ := mass_bound hh k x
  let A := max M |B 0|
  have ha : 0 ≤ A := hM.trans (le_max_left ..)
  have h (r : ℝ) (hr : 0 ≤ r) : |B r| ≤ A := by
    rcases hr.eq_or_lt with he|he
    · rw [← he]; exact le_max_right ..
    exact (hB r he).1.trans (le_max_left ..)
  refine ⟨A*W,by positivity,fun K hK ρ i => ?_⟩
  obtain ⟨hl,hq,_⟩ := law_bound hc hh k x hK ρ 0
  rw [mul_assoc]
  exact (four_bound (hw ρ).1 ha h hl hq i).trans (mul_le_mul_of_nonneg_left (hw ρ).2 ha)

theorem second_bound (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (hc : 0 < c) (hh : 0 < h) (k x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K, Good K → ∀ (ρ : FiniteMeasure ℝ), d ≤ Z h k x ρ →
      ∀ (y : ℝ) (i : Fin 4), ‖NG.rightSecond
      (NG.shapeValue (Bsharp x₀ β p) i c h k x K) ρ y‖ ≤ D := by
  obtain ⟨_,_,_,M,hM,hB⟩ := Bsharp_regular hx hβ p
  obtain ⟨W,hW,hw,_⟩ := mass_bound hh k x
  refine ⟨W^2*(15*M/d),by positivity,fun K hK ρ hρ y i => ?_⟩
  have hz := hd.trans_le hρ
  obtain ⟨hl,hq,hs⟩ := law_bound hc hh k x hK ρ y
  have hjet := (curve_jet_bounds (Bsharp x₀ β p) (z := Z h k x ρ) (r := 0)
    (g := originalG (shapeCoordinate c h x y)) (k := K y y) hM hz le_rfl hl hq
    (originalG_bound _) hs (hK.2 y y) (by simpa using (hB _ hz).1)
    (by simpa using (hB _ hz).2.1) (by simpa using (hB _ hz).2.2) i).2
  rw [add_zero] at hjet
  rw [atom_second hx hβ p hc hh hK hz,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (sq_le_sq.mpr ((hw y).trans (le_abs_self _)))
    (hjet.trans (div_le_div_of_nonneg_left (by positivity) hd hρ)) (abs_nonneg _) (sq_nonneg _)

end Unified.NGL
