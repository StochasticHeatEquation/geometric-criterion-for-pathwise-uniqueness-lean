import QZR9Sign
import Complete16
import Unified.Theory09.Coefficient

/-! The physical path may have atoms. Multiplying the heat weight by
a positive scalar does not affect the normalized measure. The zero
measure uses zero tests even though L18 chooses a Dirac reference law. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped ENNReal
namespace Unified.QuantZoom
open Gen.Par (ev)
set_option maxHeartbeats 1200000
variable {α j k h : ℝ}

theorem normalized_scale {a T : ℝ → ℝ} {m : Measure ℝ} {c : ℝ}
    (cc : 0 < c) (ma : Measurable a) (mt : Measurable T) (pa : ∀ y, 0 ≤ a y) :
    Theory08.normalized (fun y => c*a y) T m = Theory08.normalized a T m := by
  have me : (fun y => ENNReal.ofReal (c*a y)) =
      ENNReal.ofReal c • (fun y => ENNReal.ofReal (a y)) := by
    funext y
    exact ENNReal.ofReal_mul cc.le
  have nn : 0 ≤ ∫ y, a y ∂m := integral_nonneg pa
  have e : 1 / (c * ∫ y, a y ∂m) * c = 1 / ∫ y, a y ∂m := by
    rw [one_div,one_div,mul_inv_rev,mul_assoc,inv_mul_cancel₀ cc.ne',mul_one]
  unfold Theory08.normalized
  rw [integral_const_mul,me,withDensity_smul _ ma.ennreal_ofReal,
    Measure.map_smul _ mt.aemeasurable,smul_smul,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (mul_nonneg cc.le nn)),e]

theorem heat_read (r : Regime α j k) (hh : 0 < h) (x : ℝ) :
    r.par.weight h x = Theory09.weight h k x := by
  funext y
  change h ^ (-(k+1/2)) * Gen.Par.φ * Real.exp (-(x-y)^2/(2*h)) =
    h ^ (-k) * heatKernel h (x-y)
  rw [SheTheorem.heatKernel,ite_eq_left hh,show -(k+1/2) = -k + -(1/2:ℝ) by ring,
    Real.rpow_add hh,Real.rpow_neg hh.le (1/2),← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
  simp only [Gen.Par.φ,mul_inv_rev]
  ring

theorem now_z (r : Regime α j k) (hh : 0 < h) (x : ℝ) (ν : FiniteMeasure ℝ) :
    (r.par.stateAt (ν : Measure ℝ) h x hh).z = Z k h x ν := by
  change (∫ y, r.par.weight h x y ∂(ν : Measure ℝ)) = _
  rw [heat_read r hh,physical_z hh]
  unfold Theory09.weight
  rw [integral_const_mul]
  rfl

theorem now_n (r : Regime α j k) (hh : 0 < h) (x : ℝ) (ν : FiniteMeasure ℝ)
    (hz : 0 < Z k h x ν) :
    (r.par.stateAt (ν : Measure ℝ) h x hh).n = shapeLaw j k h x ν := by
  have pos : 0 < ∫ y, r.par.weight h x y ∂(ν : Measure ℝ) := by
    rw [← now_z r hh x ν] at hz
    exact hz
  change r.par.safeLaw (ν : Measure ℝ) h x = _
  rw [Gen.Par.safeLaw,ite_eq_left pos,heat_read r hh]
  have mt := r.par.tw h x
  have ma : Measurable (fun y : ℝ => heatKernel h (x-y)) :=
    (continuous_heatKernel hh).measurable.comp (measurable_const.sub measurable_id)
  unfold Theory09.weight
  rw [normalized_scale (Real.rpow_pos_of_pos hh (-k)) ma mt (fun _ => heatKernel_nonneg _ _)]
  have e : r.par.coordT h x = fun y => Real.sqrt (shapeC j k / h) * (y-x) := by
    funext y
    simp only [Gen.Par.coordT,par_c r]
  rw [e]
  rfl

theorem now_psi (r : Regime α j k) (B : Polys) (hh : 0 < h) (x : ℝ) (ν : FiniteMeasure ℝ) :
    let q := r.par.stateAt (ν : Measure ℝ) h x hh
    r.par.psi B.suite q.z q.n = psi α j k B h x ν := by
  intro q
  have nz : 0 ≤ Z k h x ν := q.nz.trans_eq (now_z r hh x ν)
  have ez : q.z = Z k h x ν := now_z r hh x ν
  rw [ez]
  rcases nz.eq_or_lt with he | he
  · rw [psi_zero he.symm,← he]
    exact (r.par.zero B.suite q.n).1
  have e : q.n = shapeLaw j k h x ν := now_n r hh x ν he
  rw [e,par_psi r]

/-- Exact adjoint before Fubini, for the original tensor test on the
same finite state. The signs of both spatial terms are fixed here. -/
theorem physical_adjoint (r : Regime α j k) (B : Polys) (hh : 0 < h)
    (p : ℝ × ℝ) (ν : FiniteMeasure ℝ) (τ : ℝ) (φ : ℝ → ℝ) :
    let q := r.par.stateAt (ν : Measure ℝ) h p.2 hh
    let z := Z k h p.2 ν
    let ψ := psi α j k B h p.2 ν
    r.par.adjoint B.suite τ h (φ h * χ p) (deriv φ h * χ p)
      (φ h * χs p) (φ h * χxx p) q =
      ((1+τ)*φ h + h*deriv φ h) * (χ p * ψ) -
        (h*φ h) * (χs p * (ψ - primitive α j k B.bB z) +
          (χxx p/2)*primitive α j k B.bF z) := by
  intro q z ψ
  have a : r.par.psi B.suite q.z q.n = ψ := now_psi r B hh p.2 ν
  have b : r.par.H B.suite.B q.z = primitive α j k B.bB z := by
    rw [show q.z = z from now_z r hh p.2 ν]
    exact par_H r _ _
  have c : r.par.H B.suite.F q.z = primitive α j k B.bF z := by
    rw [show q.z = z from now_z r hh p.2 ν]
    exact par_H r _ _
  rw [Gen.Par.adjoint,Gen.Par.weak,Gen.Par.test,a,b,c]
  ring

end Unified.QuantZoom
