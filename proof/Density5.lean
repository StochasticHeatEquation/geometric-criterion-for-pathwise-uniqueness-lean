import ShapeParams
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

theorem powerA {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    h*(h^(-(P.k+1/2))*φ*g^(1/P.c))^P.d = h^(P.β/2)*φ^P.d*g^(1-P.β) := by
  have hf : 0 < φ := by unfold φ;positivity
  have hd := P.dp
  have he : 1+(-(P.k+1/2))*P.d=P.β/2 := by
    have t := P.driftScale
    unfold β
    unfold d at *
    linarith
  have e : 1/P.c*P.d=1-P.β := by
    have hp : 0 < 1-P.β := by linarith [P.beta.2]
    unfold c
    field_simp
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) hf.le,
    ← rpow_mul hh.le,← rpow_mul hg.le,e,← he,rpow_add hh,rpow_one]
  ring

theorem density {h g n ρ a : ℝ} (hh : 0 < h) (hg : 0 < g) (hn : 0 ≤ n)
    (hr : 0 ≤ ρ) (hz : 0 < z) (ha : a = h^(-(P.k+1/2))*φ*g^(1/P.c))
    (he : a*ρ/z = n*√(P.c/h)) :
    h*ρ^P.j*z*(a/z)^P.α = z^(1-P.d)*φ^P.p*P.c^(P.β/2)*√(P.c/h)*n*
      (g^(1-P.β)*(n/φ)^P.β) := by
  have hf : 0 < φ := by unfold φ;positivity
  have hc := P.cp
  have ha' : 0 < a := by rw [ha];positivity
  have h1 : h*a^P.d = h^(P.β/2)*φ^P.d*g^(1-P.β) := ha ▸ P.powerA hh hg
  have h2 : (√(P.c/h))^P.β = P.c^(P.β/2)/h^(P.β/2) := by
    rw [sqrt_eq_rpow,← rpow_mul (by positivity),show (1:ℝ)/2*P.β=P.β/2 by ring,div_rpow hc.le hh.le]
  calc
    _ = z^(1-P.d)*(h*a^P.d)*(a*ρ/z)^P.j := by
      rw [rpow_sub hz,rpow_one,div_rpow ha'.le hz.le,div_rpow (by positivity) hz.le,
        mul_rpow ha'.le hr,show P.α=P.d+P.j by unfold d;ring,rpow_add ha',rpow_add hz]
      field_simp
    _ = _ := by
      rw [he,h1,show P.j=1+P.β by unfold β;ring,
        mul_rpow hn (by positivity),rpow_add (show 0 < √(P.c/h) by positivity),rpow_one,h2,
        ← P.peq,rpow_add hf,div_rpow hn hf.le]
      have e : n^(1+P.β) = n*n^P.β := by
        rcases hn.eq_or_lt with h|h
        · rw [← h,zero_rpow (by linarith [P.beta.1]),zero_mul]
        rw [rpow_add h,rpow_one]
      rw [e]
      field_simp
#print axioms density
end Gen.Par
