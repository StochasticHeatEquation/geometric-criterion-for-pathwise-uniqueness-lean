import Actual.Inputs
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported

variable {ν₀ : Measure ℝ} {ν₁ ν₂ : Measure Point} [SFinite ν₀] [SFinite ν₁] [SFinite ν₂]
    (I : Pulse ν₀) (N : Pulse ν₁) (B : Pulse ν₂) {T : ℝ} {u : ℝ → ℝ → ℝ}

def superpose (t x : ℝ) := density I t x + density N t x - density B t x

def combine (f : ℝ →ᵇ ℝ) (t : ℝ) := response I f t + response N f t - response B f t

theorem combine_projection (f : ℝ →ᵇ ℝ)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t =ᵐ[volume] superpose I N B t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x, u t x * f x) = combine I N B f t := by
  filter_upwards [he,ae_restrict_of_ae (projection I f),ae_restrict_of_ae (projection N f),
    ae_restrict_of_ae (projection B f)] with t ht hi hn hb
  unfold combine
  have hs := integral_sub ((density_int I f t).add (density_int N f t)) (density_int B f t)
  simp only [Pi.add_apply] at hs
  rw [← hi,← hn,← hb,← MeasureTheory.integral_add (density_int I f t) (density_int N f t),
    ← hs]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx,superpose,sub_mul,add_mul]

theorem combine_step {f : C_c(ℝ,ℝ)} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t =ᵐ[volume] superpose I N B t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ x, u t x * f x) = accumulated I f.toBoundedContinuousFunction t +
        1/2 * (∫ r in Ioc 0 t, ∫ x, u r x * deriv (deriv f) x) +
        (accumulated N f.toBoundedContinuousFunction t - accumulated B f.toBoundedContinuousFunction t) := by
  filter_upwards [combine_projection I N B f.toBoundedContinuousFunction he,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hm := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ht'.2) (combine_projection I N B (second f hf) he))
  change (∫ r in Ioc 0 t, ∫ x, u r x * deriv (deriv f) x) =
    ∫ r in Ioc 0 t, combine I N B (second f hf) r at hm
  change (∫ x, u t x * f x) = combine I N B f.toBoundedContinuousFunction t at ht
  rw [ht,hm]
  unfold combine
  rw [response_step I hf,response_step N hf,response_step B hf]
  have hI := response_int I (second f hf) t
  have hN := response_int N (second f hf) t
  have hB := response_int B (second f hf) t
  have hs := integral_sub (Integrable.add hI hN) hB
  simp only [Pi.add_apply] at hs
  rw [hs,MeasureTheory.integral_add hI hN]
  ring

end SHEClosed.Actual.Limit
