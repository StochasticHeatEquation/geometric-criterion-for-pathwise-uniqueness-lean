import Heat5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

variable (M : Stats)
def physical (z u w l1 l2 l3 : ℝ) :=
  (deriv (fun x => P.coord A x u w - P.H A.B x) z * l1 +
  deriv (fun x => P.coord A z x w - P.H A.B z) u * l2 +
  deriv (fun x => P.coord A z u x - P.H A.B z) w * l3)/2

theorem generator {r u w X : ℝ → ℝ} {h x l1 l2 l3 J σ : ℝ}
    (hh : 0 < h) (hz : 0 < z) (hr : r h = z) (hu : u h = z*M.G) (hw : w h = z^2*M.C)
    (dr : DifferentiableAt ℝ r h) (du : DifferentiableAt ℝ u h) (dw : DifferentiableAt ℝ w h)
    (hx : X x = z) (dx : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ X t)
    (ddx : DifferentiableAt ℝ (deriv X) x)
    (h1 : -h*deriv r h + h*l1/2 = P.k*z)
    (h2 : -h*deriv u h + h*l2/2 = P.k*z*M.G + z*P.BG M)
    (h3 : -h*deriv w h + h*l3/2 = 2*P.k*z^2*M.C + z^2*P.BC M)
    (hl : h*l1 = z*(M.m/P.c-1)) (hlx : deriv (deriv X) x = l1)
    (hg : h*(deriv X x)^2 = z^2*M.u/P.c)
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (hs : P.Inverts T A.S) (hb : P.Inverts T A.B) (hj : P.Inverts T A.J) (hp : P.Inverts T A.W)
    (hn : h*J = P.scale z * P.relativeNoise A M T z) :
    -h * deriv (fun t => P.coord A (r t) (u t) (w t)) h + σ * P.coord A z (u h) (w h) +
      h*(P.physical A z (u h) (w h) l1 l2 l3 + J) -
      h/2*deriv (deriv (fun t => P.H A.F (X t))) x =
        z*P.Ω z*P.shape A M σ (P.v z) := by
  have e := (P.path A dr.hasDerivAt du.hasDerivAt dw.hasDerivAt (hr.symm ▸ hz : 0 < r h)).deriv
  have f := P.spatial A dx.self_of_nhds.hasDerivAt dx ddx.hasDerivAt (hx.symm ▸ hz : 0 < X x)
  rw [hx,hlx] at f
  have g := P.partials A hz (u h) (w h)
  rw [e,f,physical,g.1,g.2.1,g.2.2,hr,hu,hw,mul_div_cancel_left₀ _ hz.ne',
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hz.ne'),shape,mul_add (z*P.Ω z),← P.heat A M hz,
    ← P.reduceNoise A M hz T hs hb hj hp,← hn]
  rw [coord,show z^2*M.C/z = z*M.C by field_simp]
  have hc := P.cp
  linear_combination (norm := (field_simp; ring))
    P.gradient A z M.G M.C*h1 + P.sharp A.W z*h2 + P.sharp A.J z/z*h3 -
    (P.sharp A.B z+P.sharp A.F z)/2*hl - P.d/z*P.sharp (D A.F) z/2*hg
#print axioms generator
end Gen.Par
