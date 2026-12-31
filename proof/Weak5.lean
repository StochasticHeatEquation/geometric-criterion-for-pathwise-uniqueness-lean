import Stop5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

def weak (q r : State) (a b c : ℝ) :=
  a * P.psi A q.z q.n + b * P.test A r.z r.n + c * P.H A.F q.z

theorem removeStops {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → State) (r : ℕ → X → State) (active : ℕ → Set X)
    (a b c : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (stop : ∀ᵐ x ∂μ, (∀ᶠ i in atTop, x ∈ active i ∧ r i x = q x) ∨
      ((q x).z = 0 ∧ Tendsto (fun i => (r i x).z) atTop (𝓝 0)))
    (meas : ∀ i, AEStronglyMeasurable (fun x => P.weak A (q x) (r i x)
      ((active i).indicator a x) (b x) ((active i).indicator c x)) μ)
    (neg : ∀ i, (∫ x, P.weak A (q x) (r i x)
      ((active i).indicator a x) (b x) ((active i).indicator c x) ∂μ) ≤ 0) :
    (∫ x, P.weak A (q x) (q x) (a x) (b x) (c x) ∂μ) ≤ 0 := by
  obtain ⟨M,hM,hm⟩ := P.bounded A
  refine le_of_tendsto ?_ (show ∀ᶠ i in atTop, _ from Eventually.of_forall neg)
  apply tendsto_integral_of_dominated_convergence (fun x => |a x| * M+|b x| * M+|c x| * M) meas
    (((ha.abs.mul_const M).add (hb.abs.mul_const M)).add (hc.abs.mul_const M))
  · intro i
    filter_upwards with x
    have hq := hm _ (q x).nz _ (q x).prob
    have hr := hm _ (r i x).nz _ (r i x).prob
    have hh (f : X → ℝ) : |(active i).indicator f x| ≤ |f x| := by
      by_cases h : x ∈ active i <;> simp [h]
    rw [weak,Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul];exact mul_le_mul (hh a) hq.1 (abs_nonneg _) (abs_nonneg _)
    · rw [abs_mul];exact mul_le_mul_of_nonneg_left hr.2.1 (abs_nonneg _)
    · rw [abs_mul];exact mul_le_mul (hh c) hq.2.2.1 (abs_nonneg _) (abs_nonneg _)
  filter_upwards [stop] with x hx
  rcases hx with hx|⟨hz,ht⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hx] with i hi
    simp [hi.1,hi.2]
  · have h := (tendsto_const_nhds (x := b x)).mul (P.small A (fun i => r i x) ht)
    obtain ⟨h1,h2,h3⟩ := P.zero A (q x).n
    simpa [weak,hz,h1,h2,h3] using h
#print axioms removeStops
end Gen.Par
