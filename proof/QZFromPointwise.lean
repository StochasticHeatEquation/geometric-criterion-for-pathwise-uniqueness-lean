import QZQuantitativeReturn
import Pointwise7

/-! Translate the literal five polynomials and the physical tests to the
L18 definitions. This discharges the boundedness field for all states. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal
namespace Unified.QuantZoom
open Gen.Par (ev suiteOf)
open Local17.Physical (Law powerIndex)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
universe v
variable {α j k τ h x z : ℝ} {K : Law}

def Regime.par (r : Regime α j k) : Gen.Par :=
  ⟨α,j,k,r.alpha,r.top,r.jlo,r.jhi,r.scale,r.lo,r.hi⟩

def Polys.suite (B : Polys) : Gen.Par.Suite :=
  suiteOf B.S B.J B.P₀ B.bB B.bF B.zeroJ

theorem par_d (r : Regime α j k) : r.par.d = d j k := r.d_eq.symm

theorem par_c (r : Regime α j k) : r.par.c = shapeC j k := by
  rw [Gen.Par.c,par_d]
  rfl

theorem par_offset (r : Regime α j k) : r.par.Lambda = offset α j k := by
  rw [Gen.Par.Lambda,par_c]
  simp only [offset,shapeL,Theory07.phiZero,Gen.Par.φ,one_div]
  rfl

theorem par_v (r : Regime α j k) (z : ℝ) : r.par.v z = fraction α j k z := by
  rw [Gen.Par.v,par_d,par_offset]
  rfl

theorem par_omega (r : Regime α j k) (z : ℝ) : r.par.Ω z = omega α j k z := by
  rw [Gen.Par.Ω,par_v]
  rfl

theorem D_eval (B : Polynomial ℝ) : CertSign.D (ev B) = ev (diffP B) := by
  funext t
  exact (diffP_eval B t).symm

theorem par_R (r : Regime α j k) (B : Polynomial ℝ) (t : ℝ) :
    r.par.RB (ev B) t = R j k B t := by
  rw [R_actual r]
  change CertSign.R (α-1) (α-j) (ev B) t =
    CertBernstein.R (α-1) (α-j) (ev B) t
  unfold CertSign.R CertBernstein.R
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [CertSign.K,CertBernstein.kernel,CertBernstein.base,neg_div,
    CertSign.shift,CertBernstein.shift,inv_pow,div_eq_mul_inv _ (_ ^ 6),mul_comm
      ((CertSign.den t s ^ 6)⁻¹)]
  rfl

theorem par_sharp (r : Regime α j k) (B : Polynomial ℝ) (z : ℝ) :
    r.par.sharp (ev B) z = omega α j k z * R j k B (fraction α j k z) := by
  rw [Gen.Par.sharp,par_v,par_omega,par_R]

theorem par_H (r : Regime α j k) (B : Polynomial ℝ) (z : ℝ) :
    r.par.H (ev B) z = primitive α j k B z := by
  simp only [Gen.Par.H,primitive,par_sharp r]

theorem par_psi (r : Regime α j k) (B : Polys) (h x : ℝ) (ν : FiniteMeasure ℝ) :
    r.par.psi B.suite (Z k h x ν) (shapeLaw j k h x ν) = psi α j k B h x ν := by
  let z := Z k h x ν
  let n := shapeLaw j k h x ν
  change z*r.par.sharp (ev B.S) z + z*r.par.sharp (ev B.J) z*Theory08.C n +
    z*r.par.sharp (ev B.P₀) z*Theory08.G n =
    z*omega α j k z * coeff j k B (fraction α j k z) (Theory08.C n) (Theory08.G n)
  simp only [par_sharp r,coeff]
  ring

theorem uniform_tests (r : Regime α j k) (B : Polys) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ x : ℝ, ∀ ν : FiniteMeasure ℝ,
      |psi α j k B h x ν| ≤ M ∧
      |primitive α j k B.bB (Z k h x ν)| ≤ M ∧
      |primitive α j k B.bF (Z k h x ν)| ≤ M := by
  obtain ⟨M,hM,hm⟩ := r.par.bounded B.suite
  refine ⟨M,hM,?_⟩
  intro h hh x ν
  have zn : 0 ≤ Z k h x ν := heatMomentNonneg _ _
  rcases zn.eq_or_lt with hz | hz
  · simp [hz.symm, primitive, hM, psi]
  have e := hm _ zn _ (law_probability hh hz j)
  rw [← par_psi r,← par_H r B.bB,← par_H r B.bF]
  exact ⟨e.1,e.2.2.2,e.2.2.1⟩

end Unified.QuantZoom
