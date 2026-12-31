import L14Increment.Slab
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Local17.Physical L14Amplitude Group12.Increment
variable {φ : ℕ → ℕ}

theorem charge_limit (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    {Ξ : Type*} (hφ : StrictMono φ) (w v : ℕ → Paths.Field Ξ) (ξ : ℕ → Ξ)
    (x u : Paths.Field Ω) (ω : Ω) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0)
    (hw : Energy (slab t) (fun n => slice (w n) (ξ n)) (slice x ω))
    (hv : Energy (slab t) (fun n => slice (v n) (ξ n)) (slice u ω))
    (l : ∀ n, ∀ᵐ z ∂slab t, slice (v n) (ξ n) z ≤ slice (w n) (ξ n) z) :
    Tendsto (fun n => (row i (φ n)).charge γ (w n) (v n) (back f r t) t (ξ n))
      atTop (𝓝 (Resolve.charge (excessField (orderedAlpha i * γ) u (gap x u))
        (orderedAlpha i) (orderedAlpha i * γ) f r t ω)) := by
  let c := back f r t
  let a := orderedAlpha i
  let j := a * γ
  let g (z : ℝ≥0 × ℝ) := (c z)^a * ((slice x ω z:ℝ)^j - (slice u ω z:ℝ)^j)
  let b (n : ℕ) (z : ℝ≥0 × ℝ) :=
    clock i γ (φ n) (c z) z.2 (slice (w n) (ξ n) z) (slice (v n) (ξ n) z)
  obtain ⟨mc,C,hC⟩ := back_good f r t
  have hc (z) : c z ∈ Icc 0 C := ⟨back_pos _ _ _ _, (le_abs_self _).trans
    (by rw [← Real.norm_eq_abs]; exact hC z)⟩
  have pC : 0 ≤ C := (hc (0,0)).1.trans (hc (0,0)).2
  have pa := zero_lt_one.trans (alpha_range i).1
  have pj := mul_pos pa ((one_div_pos.mpr pa).trans_le hg.1)
  have ho : ∀ᵐ z ∂slab t, slice u ω z ≤ slice x ω z := by
    filter_upwards [hw.2.2.2.2.1,hv.2.2.2.2.1,ae_all_iff.mpr l] with z p q e
    exact NNReal.coe_le_coe.mp (le_of_tendsto_of_tendsto q p
      (Eventually.of_forall fun n => NNReal.coe_le_coe.mpr (e n)))
  have ig : Integrable g (slab t) := by
    unfold g
    simp only [mul_sub]
    exact (power_integrable i hg hw mc hc).sub (power_integrable i hg hv mc hc)
  have ib n : Integrable (b n) (slab t) := clock_integrable i hg (φ n) (hw.1 n) (hv.1 n)
    (hw.2.2.1 n) (l n) mc hc measurable_snd
  rw [gap_charge x u ω pj _ _ _ _ ho ig]
  have err := clock_subseq i hg hφ hw hv l mc hc pC measurable_snd
  have main : Tendsto (fun n => ∫ z, b n z ∂slab t) atTop (𝓝 (∫ z, g z ∂slab t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) err
    rw [← integral_sub (ib n) ig,Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  exact main.congr' (Eventually.of_forall fun n =>
    (row_charge i γ (φ n) (w n) (v n) _ t (ξ n) (ib n)).symm)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.charge_limit
