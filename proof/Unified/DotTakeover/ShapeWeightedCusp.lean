import Unified.DotTakeover.ShapeBudget
import Unified.Theory09.Actual

open MeasureTheory Set Filter Polynomial SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09

/-- Signed bounded scalar factors can remain in the stopped integral during
the L² diagonal convergence. The proof uses the same actual mollifier
correlation and density clock as the inherited source. -/
theorem weighted_stopped_diagonal_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {f : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hf : ∀ᵐ ω ∂μ, MemLp (f ω) 2 volume)
    (hclock : Integrable (fun ω => ∫ t, f ω t ^ 2) μ)
    {C : Ω → ℝ} (hC : Measurable C) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ᵐ ω ∂μ, abs (C ω) ≤ M) :
    Tendsto (fun η => ∫ ω, C ω * diagonal κ (f ω) η ∂μ) (𝓝 0)
      (𝓝 (∫ ω, C ω * (∫ t, f ω t ^ 2 ∂volume) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun η => ?_)
    (.of_forall fun η => ?_) (hclock.const_mul M) ?_
  · have h : Measurable (fun p : (Ω × ℝ) × ℝ => f p.1.1 (p.1.2 - η * p.2)) :=
      hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub
        (measurable_const.mul measurable_snd)))
    have hh : AEStronglyMeasurable (fun ω => diagonal κ (f ω) η) μ :=
      (hm.mul (h.stronglyMeasurable.integral_prod_right' (ν := κ)).measurable).aestronglyMeasurable.integral_prod_right' (ν := volume)
    exact hC.aestronglyMeasurable.mul hh
  · filter_upwards [hf,hBound] with ω hω hCω
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hCω (diagonal_bound κ (hm.comp measurable_prodMk_left) hω η)
      (abs_nonneg _) hM
  · filter_upwards [hf] with ω hω
    exact (diagonal_limit κ (hm.comp measurable_prodMk_left) hω).const_mul (C ω)

/-- Actual common-stop normalized law, multiplied by the transformed prefactor
z Bsharp(z) as required by the cusp test. The full signed coefficient remains
inside the integral, not outside the expectation. -/
theorem shape_weighted_cusp_limit {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {α a h : ℝ} (H : Paths.PathData P F α μ X u) (ha : 0 < a) (hh : a ≤ h)
    (γ k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X])
    {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hk : HasCompactSupport φ) (hnn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) :
    let ν := stopped P (shapeStop X u a (α*γ) n T t)
    let w := weight h k x
    let z := weightedMass u w
    let N := fun p => normalized (Real.sqrt (c/h)) x (z p) w (leftField u p)
    let A := fun p => z p * Bsharp x₀ β B (z p)
    Tendsto (fun η => (-(2*119/100:ℝ)*c/h) * ∫ p, A p * (∫ r, N p r *
      (∫ s, dilate φ η (r-s)*N p s)) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 ((-(2*119/100:ℝ)*c/h) * ∫ p, A p * (∫ r, N p r ^ 2) ∂ν)) := by
  intro ν w z N A
  have ht := ha.trans_le hh
  have hs : 0 < Real.sqrt (c/h) := Real.sqrt_pos.mpr (div_pos hc ht)
  obtain ⟨d,W,hd,hW,hwin⟩ := stopped_window H ha hh (α*γ) |x| k hn T t
  have hw := weight_measurable ht k x
  obtain ⟨_,W',_,hW',hWb⟩ := weight_window ha hh |x| k
  have hwb' (y : ℝ) : abs (w y) ≤ W' := by
    rw [abs_of_nonneg (weight_nonneg ht k x y)]
    exact (hWb h ⟨hh,le_rfl⟩ x le_rfl y).2
  have hz : ∀ᵐ p ∂ν, d ≤ z p := by
    filter_upwards [hwin] with p hp
    exact (hp h ⟨hh,le_rfl⟩ x le_rfl).1.1
  have hzM : ∀ᵐ p ∂ν, z p ≤ W*n := by
    filter_upwards [hwin] with p hp
    exact (hp h ⟨hh,le_rfl⟩ x le_rfl).1.2
  have hzm := weightedMass_measurable H.predictable hw
  have hu := measurable_leftField H.predictable
  have hle : shapeStop X u a (α*γ) n T t ≤ energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨h2,hclock⟩ := stopped_square (P := P) H.predictable
    (shapeStop_time H ha (α*γ) n T t) hle
  have hm : Measurable (Function.uncurry N) := by
    have h : Measurable (fun p : (Ω × ℝ) × ℝ =>
        leftField u p.1 (x+(Real.sqrt (c/h))⁻¹*p.2)) :=
      hu.comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
    unfold Function.uncurry N normalized
    exact ((measurable_const.mul (hzm.comp measurable_fst)).inv).mul
      ((hw.comp (measurable_const.add (measurable_const.mul measurable_snd))).mul h)
  have hN : ∀ᵐ p ∂ν, MemLp (N p) 2 volume := by
    filter_upwards [hz,h2] with p hp h2p
    exact (normalized_energy (x := x) hs hd hp hw hwb' (hu.comp measurable_prodMk_left) h2p).1
  have hNI : Integrable (fun p => ∫ r, N p r ^ 2) ν := by
    apply (hclock.const_mul (((Real.sqrt (c/h))*d)⁻¹ ^ 2 * W'^2 * Real.sqrt (c/h))).mono'
      ((hm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    filter_upwards [hz,h2] with p hp h2p
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (normalized_energy (x := x) hs hd hp hw hwb' (hu.comp measurable_prodMk_left) h2p).2
  obtain ⟨_,hB,_,M,hM,hBb⟩ := Bsharp_regular hx₀ hβ B
  have hAm : Measurable A := hzm.mul (hB.comp hzm)
  have hAM : ∀ᵐ p ∂ν, abs (A p) ≤ W*n*M := by
    filter_upwards [hz,hzM] with p hp hp'
    unfold A
    rw [abs_mul,abs_of_nonneg (hd.le.trans hp)]
    exact mul_le_mul hp' (hBb _ (hd.trans_le hp)).1 (abs_nonneg _) (by positivity)
  letI := law_prob hφ hk hnn hi
  have hD := weighted_stopped_diagonal_limit (mollifierLaw φ) hm hN hNI hAm
    (by positivity : 0 ≤ W*n*M) hAM
  refine ((tendsto_const_nhds (x := -(2*119/100:ℝ)*c/h)).mul (hD.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have he : 0 < η := hη
  simp_rw [diag_dilate hφ hnn he]

#print axioms weighted_stopped_diagonal_limit
#print axioms shape_weighted_cusp_limit
end Unified.DotTakeover.ShapeGenerator
