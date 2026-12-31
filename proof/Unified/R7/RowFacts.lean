import Unified.R7.AllMoments
import Unified.R7.CertAlignmentV2
import Unified.R7.CertSupportV2
import PaperProjection
import Unified.DotTakeover.Fourier24
import Unified.R7.GridEndpoint
import Boxes

noncomputable section
namespace L29Rows
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open Unified.Theory02 (Row evalRow mass gramRow)
open CertAlignment
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
abbrev l : ℝ := 119/100
def K := (Unified.Theory02.kernel l).xx
def zR (R : ℝ) := (R^2+2*R/l)⁻¹
variable {n : ℝ → ℝ} {q β p : ℝ}

theorem gram_tail (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (β : ℝ) :
    let Y := actualY n β
    (∀ a b, evalRow (gramRow 5 mass a b) Y ≤ 0 ∧
      evalRow (gramRow 6 (Unified.Theory02.kernel l) a b) Y ≤ 0) ∧
    (∀ R t : ℝ, 0 < R → 0 ≤ t →
      (2*t*(1-zR R*Y 3)-t^2)/CertAnalytic.tailNorm l R (zR R)-Y 6 ≤ 0) := by
  intro Y
  have hn2 := (memLp_two_iff_integrable_sq hn.integrable.aestronglyMeasurable).mpr
    (show Integrable (fun x => n x^2) by simpa only [sq] using hn.square)
  have hl : 0 < l := by norm_num [l]
  haveI : IsProbabilityMeasure (law n) := by
    constructor
    unfold law
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hn.integrable hn.nonneg,hn.mass,ENNReal.ofReal_one]
  constructor
  · have h0 : Unified.Theory02.test 0 = gauss := by
      funext x; simp [Unified.Theory02.test,gauss]
    have h2 : Unified.Theory02.test 2 = fun x => x^2*gauss x := by
      funext x; simp [Unified.Theory02.test,gauss]
    intro a b
    exact Unified.Theory02.actualRows (μ := law n) (Y := Y) hl hn2 hn.nonneg rfl rfl rfl
      (read_C hn l).symm (by rw [h0,read_avg hn]; rfl) (by rw [h2,read_avg hn]; rfl) a b
  intro R t hr ht
  have h := (CertAnalytic.cert_projections hn2 hn.nonneg hn.integrable hn.mass
    (by simpa only [mul_comm] using hm)).2.2.2.2.2.2.2 R hr
  change (max 0 (1-zR R*((∫ x, x^2 ∂law n)-(∫ x, x ∂law n)^2)))^2 ≤
    Unified.Theory02.energy l (law n)*CertAnalytic.tailNorm l R (zR R) at h
  rw [read_C hn,read_avg hn,read_avg hn] at h
  apply CertSupport.parabolic_row ht _ h
  let z := zR R
  have he : 0 < R-2*z*R^3/3+z^2*R^5/5 := by
    nlinarith only [hr,mul_nonneg hr.le (sq_nonneg (3*z*R^2-5))]
  change 0 < CertAnalytic.tailNorm l R z
  unfold CertAnalytic.tailNorm
  positivity

theorem square_rows (hn : Density n) (hb : 0 ≤ β) (hp : β ≤ 1/2) (x y a : ℝ) :
    let Y := actualY n β
    Y 15 ≥ 2*x*Y 1 + 2*y*Y 12 - x^2*Y 9 - 2*x*y*(Y 9-Y 16) -
      y^2*((1+2*a)*(Y 9-Y 16)-(2*a+a^2)*Y 9+a^2) ∧
    Y 15 ≥ Y 13 + 2*x*(Y 1-Y 12) - x^2*Y 16 ∧
    Y 13-Y 2 ≥ 2*x*(Y 12-Y 10)-x^2*(Y 9-Y 16-Y 17) ∧
    Y 13-Y 2 ≥ -2*y*(Y 7-Y 8)-y^2*((Y 6)^(3/2:ℝ)-Y 18) ∧
    Y 13-Y 2 ≥ 2*x*(Y 12-Y 10)-2*y*(Y 7-Y 8)-x^2*(K*(1-Y 6)+Y 17)-2*x*y*Y 9-y^2*Y 6 := by
  intro Y
  have H := CertOrdinary.density_squares (β := β) ⟨hb,hp⟩ hn x y a
  dsimp only at H
  simp only [← show law n = volume.withDensity (fun t => ENNReal.ofReal (n t)) from rfl] at H
  rw [read_C hn,read_V hn _ (zeta phiZero β n)] at H
  simp only [read_avg hn] at H
  exact H

theorem three_halves {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    c^(3/2:ℝ) ≤ a*c/2+c^2/(2*a) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg hc
    (by norm_num) (by norm_num),Real.rpow_one,← sqrt_eq_rpow]
  field_simp
  nlinarith only [mul_nonneg hc (sq_nonneg (a-√c)), congrArg (fun r => c*r) (Real.sq_sqrt hc)]

theorem max_affine {a b : ℝ} (h : q ≤ β) (h' : β ≤ p) :
    a+β*b ≤ max (a+q*b) (a+p*b) := by
  rcases le_total b 0 with hb|hb
  · exact le_max_of_le_left (by linarith only [mul_le_mul_of_nonpos_right h hb])
  · exact le_max_of_le_right (by linarith only [mul_le_mul_of_nonneg_right h' hb])

def cost (x q p : ℝ) := (PowersFull.L 1 x q p).toReal
def finite (x q p : ℝ) := PowersFull.L 1 x q p ≠ ⊤ ∧ cost x q p < 10^5

theorem power_rows (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) :
    let Y := actualY n β
    (∀ t z : ℝ, 0 < t → 0 < z →
      1-log z-max (q*log t) (p*log t)/2-Y 1/z-
        ((1-q)*Y 4+max (1-q+q/t) (1-p+p/t)*Y 3)/2 ≤ 0) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → finite x q p → finite y q p →
      phiZero*(x*Y 13-cost x q p*Y 12+y*(Y 15-Y 13)-cost y q p*(Y 1-Y 12))-Y 5 ≤ 0) := by
  intro Y
  obtain ⟨hr,hh,hb,_⟩ := PowersFull.cert_powers hn hm hq hl hu hp
  change 0 < Y 1 at hr
  constructor
  · intro t z ht hz
    have hg := hh t ht
    change -((1-β)*L29Moment.m n + β*log t + β*Y 3/t)/2 ≤ log (Y 1) at hg
    have he : L29Moment.m n = Y 3+Y 4 := (sub_add_cancel _ _).symm
    rw [he] at hg
    have hv := log_le_sub_one_of_pos (div_pos hr hz)
    rw [log_div hr.ne' hz.ne'] at hv
    have hb' : β*log t ≤ max (q*log t) (p*log t) := by
      simpa using max_affine (a := 0) (b := log t) hl hu
    have hw : 1-β+β/t ≤ max (1-q+q/t) (1-p+p/t) := by
      convert max_affine (a := 1) (b := -1+1/t) hl hu using 1
      · ring
      · congr 1 <;> ring
    have hy := actualY_nonneg hn hm (hq.trans hl) (hu.trans hp)
    have hw' : 0 ≤ Y 3 := hy 3
    have hu' : 0 ≤ Y 4 := hy 4
    rw [show β*Y 3/t = β/t*Y 3 by ring] at hg
    linarith only [hg,hv,hb',mul_le_mul_of_nonneg_right hw hw',
      mul_le_mul_of_nonneg_right hl hu']
  · intro x y hx hy hf hf'
    rw [sub_nonpos,mul_comm,← le_div_iff₀ phiZero_pos]
    exact hb x y hx.le hy.le hf.1 hf'.1

#print axioms gram_tail
#print axioms square_rows
#print axioms power_rows
end L29Rows
