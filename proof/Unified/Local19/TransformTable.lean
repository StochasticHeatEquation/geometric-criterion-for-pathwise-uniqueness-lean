import Unified.Local19.Gauss

/-! Concrete cert-table estimate. The nodal identity for a polynomial
comes from integration of the same twenty shifted factors. -/

noncomputable section
open MeasureTheory Finset

namespace Unified.Local19

def polyTransform (c : Fin 20 → ℝ) (x β v : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), kernel0 x β s * ∑ i, c i * shifted v i s

theorem polyTransform_eq (c : Fin 20 → ℝ) {x β v : ℝ} (hx : x ∈ globalX.interval)
    (hβ : β ∈ globalBeta.interval) (hv : v ∈ Set.Icc 0 1) :
    polyTransform c x β v = ∑ i, c i * exactBasis x β v i := by
  have h (s : ℝ) : kernel0 x β s * (∑ i, c i * shifted v i s) =
      ∑ i, c i * integrand x β v i s := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  unfold polyTransform
  simp_rw [h]
  rw [integral_finsetSum univ (f := fun i s => c i * integrand x β v i s)
    (fun i _ => Integrable.const_mul (integrand_integrable hx hβ hv i) _)]
  simp only [integral_const_mul, integrand, exactBasis]

namespace Rule19.Assembly

variable {g : Rule19} {T : TestedTable} (a : g.Assembly amplitudeNode T)
  (hg : g.GaussBound) (r : Fin 55) (c : Fin 20 → ℝ) {M : ℝ}

set_option maxRecDepth 4096

theorem cert_table (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) (k : Fin 22)
    (hk : ParameterDiscs globalX globalBeta
      (fun u b => polyTransform c u b (amplitudeNode r k)) (24*M))
    {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval) :
    |polyTransform c x β (amplitudeNode r k) -
      (fromGauss g a hg).read r k c x β| ≤ tableTolerance * M := by
  let q := fromGauss g a hg
  refine global_table_contraction hM hk c hc (q.basis r k)
    (fun j l i => (q.entries r k j l i : ℝ) / 2 ^ 50) ?_ (q.nodal r k) hx hβ
  intro j l
  exact polyTransform_eq c (globalX.point_mem j) (globalBeta.point_mem l) (amplitude_mem r k)

def transform (hc : ∀ i, |c i| ≤ M)
    (hk : ∀ k, ParameterDiscs globalX globalBeta
      (fun u b => polyTransform c u b (amplitudeNode r k)) (24*M))
    (ha : ∀ x ∈ globalX.interval, ∀ β ∈ globalBeta.interval,
      AmplitudeDiscs (positivePanel r) (polyTransform c x β) M) :
    Transform (fromGauss g a hg) r (positivePanel r) rfl M where
  c := c
  controls := hc
  T := polyTransform c
  kernel := hk
  amplitude := ha
  contract k j l := polyTransform_eq c (globalX.point_mem j) (globalBeta.point_mem l)
    (amplitude_mem r k)

end Rule19.Assembly
end Unified.Local19
