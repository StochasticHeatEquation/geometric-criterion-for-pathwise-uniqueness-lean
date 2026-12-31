import Window8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable (μ : Measure X) [SFinite μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
theorem bounded_fubini (a : X → ℝ) (u : X × Ω → ℝ)
    (ha : Integrable a μ) (hu : Measurable u)
    {M : ℝ} (hm : ∀ p, |u p| ≤ M) :
    Integrable (fun p : X × Ω => a p.1 * u p) (μ.prod ν) ∧
    (∫ p, a p.1 * u p ∂μ.prod ν) = ∫ x, a x * (∫ outcome, u (x,outcome) ∂ν) ∂μ := by
  have hi : Integrable (fun p : X × Ω => a p.1 * u p) (μ.prod ν) := by
    refine ((ha.norm.comp_fst ν).mul_const M).mono'
      ((ha.aestronglyMeasurable.comp_fst).mul hu.aestronglyMeasurable) (Eventually.of_forall ?_)
    intro p
    rw [norm_mul,Real.norm_eq_abs (u p)]
    exact mul_le_mul_of_nonneg_left (hm p) (norm_nonneg _)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [integral_const_mul]

theorem weak_expectation (A : Suite) (q : X × Ω → State) (hq : Readable q)
    (a b c : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ p, P.weak A (q p) (q p) (a p.1) (b p.1) (c p.1) ∂μ.prod ν) =
    ∫ x, a x * (∫ outcome, P.psi A (q (x,outcome)).z (q (x,outcome)).n ∂ν) +
      b x * (∫ outcome, P.test A (q (x,outcome)).z (q (x,outcome)).n ∂ν) +
      c x * (∫ outcome, P.H A.F (q (x,outcome)).z ∂ν) ∂μ := by
  obtain ⟨M,_,hm⟩ := P.bounded A
  have h (p : X × Ω) := hm _ (q p).nz _ (q p).prob
  obtain ⟨h1,h2,h3⟩ := P.tests_meas A q hq
  obtain ⟨i,_⟩ := bounded_fubini μ ν a _ ha h1 (fun p => (h p).1)
  obtain ⟨j,_⟩ := bounded_fubini μ ν b _ hb h2 (fun p => (h p).2.1)
  obtain ⟨k,_⟩ := bounded_fubini μ ν c _ hc h3 (fun p => (h p).2.2.1)
  have hi : Integrable (fun p => P.weak A (q p) (q p) (a p.1) (b p.1) (c p.1)) (μ.prod ν) :=
    (i.add j).add k
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae,j.prod_right_ae,k.prod_right_ae] with x hx hy hz
  have hxy : Integrable (fun outcome => a x*P.psi A (q (x,outcome)).z (q (x,outcome)).n +
      b x*P.test A (q (x,outcome)).z (q (x,outcome)).n) ν := hx.add hy
  simp only [weak]
  rw [integral_add hxy hz,integral_add hx hy,integral_const_mul,integral_const_mul,integral_const_mul]
#print axioms weak_expectation
end Gen.Par