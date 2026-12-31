import Unified.Local19.Disc
import Unified.Local19.Interpolation
import Unified.Local19.Nodes

/-! Real interior regularity used in the Rolle argument. -/

open Filter Polynomial
open Set (Icc Ioo)
open scoped Topology

namespace Unified.Local19

theorem DiscBound.analyticAt {s : Set ℝ} {f : ℝ → ℝ} {b A x : ℝ}
    (hf : DiscBound s f b A) (hb : 0 < b) (hx : s ∈ 𝓝 x) : AnalyticAt ℝ f x := by
  obtain ⟨F, hF, _, he⟩ := hf.germ hb (mem_of_mem_nhds hx)
  rw [nhdsWithin_eq_nhds.mpr hx] at he
  apply ContDiffAt.analyticAt
  exact (hF _ (Metric.mem_ball_self hb)).contDiffAt.real_of_complex.congr_of_eventuallyEq he

/-- Source: 25b7dffd, cert-chebyshev.tex. Pointwise form of the uniform
error bound for every degree < n interpolating polynomial at the exact nodes. -/
theorem cert_chebyshev_error {l h x b A : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hl : l < h) (hn : 0 < n) (hb : 0 < b) (hA : 0 ≤ A)
    (hf : DiscBound (Icc l h) f b A)
    {P : ℝ[X]} (hpdeg : P.natDegree < n)
    (hp : ∀ i, P.eval (node l h n i) = f (node l h n i))
    (hx : x ∈ Icc l h) :
    |f x - P.eval x| ≤ 2 * A * ((h - l) / (4 * b)) ^ n := by
  obtain ⟨hqdeg, hqm⟩ := nodal_degree_monic hl hn
  obtain ⟨ξ, hξ, he⟩ := interpolation_remainder hl hn (node_strictMono hl n).injective
    (node_mem hl) (hf.continuousOn hb)
    (fun _ hy => hf.analyticAt hb (Icc_mem_nhds hy.1 hy.2))
    hpdeg hp hqm hqdeg (nodal_node hl) hx
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hc := (hf.interior_estimate hb (Icc_mem_nhds hξ.1 hξ.2) n).2
  have hder : |iteratedDeriv n f ξ / n.factorial| ≤ A / b ^ n := by
    rw [abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
    exact hc.trans_eq (by ring)
  rw [he, abs_mul]
  calc
    _ ≤ A / b ^ n * (2 * ((h - l) / 4) ^ n) :=
      mul_le_mul hder (nodal_bound hl n hx) (abs_nonneg _) (by positivity)
    _ = _ := by rw [div_pow, div_pow, mul_pow]; ring

end Unified.Local19
