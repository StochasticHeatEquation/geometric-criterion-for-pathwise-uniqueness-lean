import Variation5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

def coord (z u w : ℝ) := z*P.sharp A.S z + w/z*P.sharp A.J z + u*P.sharp A.W z
def gradient (z G C : ℝ) :=
  P.sharp A.S z + P.d*P.sharp (D A.S) z + C*(P.d*P.sharp (D A.J) z-P.sharp A.J z)
    + G*P.d*P.sharp (D A.W) z

theorem coord_eq (hz : 0 < z) (n : Measure ℝ) :
    P.coord A z (z*G n) (z^2*C n) = P.psi A z n := by
  unfold coord psi
  field_simp

theorem path {r u w : ℝ → ℝ} {t a b c : ℝ}
    (hr : HasDerivAt r a t) (hu : HasDerivAt u b t) (hw : HasDerivAt w c t)
    (hz : 0 < r t) :
    HasDerivAt (fun x => P.coord A (r x) (u x) (w x))
      (a*P.gradient A (r t) (u t/r t) (w t/(r t)^2) + b*P.sharp A.W (r t)
        + c*(P.sharp A.J (r t)/r t)) t := by
  have h := ((hr.mul ((P.sharp_diff A.s hz).comp t hr)).add
    ((hw.div hr hz.ne').mul ((P.sharp_diff A.j hz).comp t hr))).add
      (hu.mul ((P.sharp_diff A.w hz).comp t hr))
  convert h using 1
  · rfl
  unfold gradient
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp
  ring

theorem partials (hz : 0 < z) (u w : ℝ) :
    deriv (fun x => P.coord A x u w - P.H A.B x) z =
      P.gradient A z (u/z) (w/z^2) - P.sharp A.B z ∧
    deriv (fun x => P.coord A z x w - P.H A.B z) u = P.sharp A.W z ∧
    deriv (fun x => P.coord A z u x - P.H A.B z) w = P.sharp A.J z/z := by
  have h := P.path A (hasDerivAt_id' z) (hasDerivAt_const z u) (hasDerivAt_const z w) hz
  have i := P.path A (hasDerivAt_const u z) (hasDerivAt_id' u) (hasDerivAt_const u w) hz
  have j := P.path A (hasDerivAt_const w z) (hasDerivAt_const w u) (hasDerivAt_id' w) hz
  exact ⟨by simpa [Pi.sub_def] using (h.sub (P.H_diff A.hB hz)).deriv,
    by simpa using (i.sub_const (P.H A.B z)).deriv,
    by simpa using (j.sub_const (P.H A.B z)).deriv⟩

theorem spatial {r : ℝ → ℝ} {t a b : ℝ} (hr : HasDerivAt r a t)
    (hd : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ r x) (hrr : HasDerivAt (deriv r) b t) (hz : 0 < r t) :
    deriv (deriv (fun x => P.H A.F (r x))) t =
      P.d/r t*P.sharp (D A.F) (r t)*a^2 + P.sharp A.F (r t)*b := by
  have e : deriv (fun x => P.H A.F (r x)) =ᶠ[𝓝 t] fun x => P.sharp A.F (r x)*deriv r x := by
    filter_upwards [hr.continuousAt.eventually (Ioi_mem_nhds hz),hd] with x hx g
    exact ((P.H_diff A.hF hx).comp x g.hasDerivAt).deriv
  rw [e.deriv_eq]
  change deriv ((P.sharp A.F ∘ r) * deriv r) t = _
  rw [(((P.sharp_diff (A.hF) hz).comp t hr).mul hrr).deriv,hr.deriv]
  simp only [Function.comp_apply]
  ring
#print axioms partials
#print axioms spatial
end Gen.Par
