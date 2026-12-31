import OrdinarySquares
open MeasureTheory Real Unified.Theory02
open Unified.Theory07 (gauss zeta phiZero)
open scoped InnerProductSpace
namespace CertOrdinary
noncomputable section
theorem norm_gauss {l : ℝ} (hl : 0 < l) :
    (kernel l).xx = ((∫ t, (deriv gauss t)^2) + l^2 * (∫ t, gauss t ^ 2))/(2*l) := by
  have he : first.u = gauss := by
    funext t
    change test 0 t = gauss t
    simp [test,gauss]
  have hd : first.v = deriv gauss := by
    rw [← he]
    exact funext fun t => (first.diff t).deriv.symm
  rw [← (actualEntries hl).xx,vec_inner hl first first,
    prod_inner first.hv first.hv,prod_inner first.hu first.hu,hd,he]
  simp only [pow_two]

theorem paper_squares {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) (1/2))
    {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ t ∂volume, 0 ≤ n t) (hi : Integrable n) (h1 : (∫ t, n t) = 1)
    (_hm : Integrable (fun t => t^2 * n t))
    (x y a : ℝ) :
    let μ : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (n t))
    let l : ℝ := 119 / 100
    let z := zeta phiZero β n
    let Q := ∫ t, z t ^ 2 / gauss t ∂μ
    let B := ∫ t, z t ^ 2 ∂μ
    let r := ∫ t, z t ∂μ
    let H := ∫ t, z t * gauss t ∂μ
    let G := ∫ t, gauss t ∂μ
    let Z := ∫ t, gauss t * (1-gauss t) ∂μ
    let C := energy l μ
    let V := ∫ t, z t * potential l μ t ∂μ
    let K := ((∫ t, (deriv gauss t)^2) + l^2 * (∫ t, gauss t ^ 2))/(2*l)
    Q ≥ 2*x*r + 2*y*H - x^2*G - 2*x*y*(G-Z) -
      y^2*((1+2*a)*(G-Z)-(2*a+a^2)*G+a^2) ∧
    Q ≥ B + 2*x*(r-H) - x^2*Z ∧
    B-r^2 ≥ 2*x*(H-r*G)-x^2*(G-Z-G^2) ∧
    B-r^2 ≥ -2*y*(r*C-V)-y^2*(C^(3/2:ℝ)-C^2) ∧
    B-r^2 ≥ 2*x*(H-r*G)-2*y*(r*C-V)-x^2*(K*(1-C)+G^2)-2*x*y*G-y^2*C := by
  have hs : Integrable (fun t => n t * n t) := hn.integrable_mul hn
  have h := density_squares hb ⟨hn0,hi,h1,hs⟩ x y a
  dsimp only at h ⊢
  rw [norm_gauss (show (0:ℝ) < 119/100 by norm_num)] at h
  exact h

#check paper_squares
#print axioms norm_gauss
#print axioms paper_squares
#print axioms Unified.Theory07.zeta_zero
end
end CertOrdinary

