import DM34Mix

/-! The flux-weighted marked read is integrated by the original isometry
and the bounded averaging operator. All representatives are joint functions. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}

section Sections
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z] {μ : Measure A}
    [SigmaFinite μ] {ν : Measure Z} [IsFiniteMeasure ν]
    {X : Z → Lp ℝ 2 μ} {H : Z → A → ℝ}

theorem section_int (hm : Measurable (Function.uncurry H))
    (he : ∀ s, H s =ᵐ[μ] X s) {C : Lp ℝ 2 μ}
    (hb : ∀ᵐ s ∂ν, ∀ᵐ z ∂μ, ‖H s z‖ ≤ ‖C z‖) : Integrable X ν := by
  have hi (s) := (Lp.memLp (X s)).ae_eq (he s).symm
  have hs : StronglyMeasurable X := by
    have e : X = fun s => (hi s).toLp _ :=
      funext fun s => Lp.ext ((he s).symm.trans (hi s).coeFn_toLp.symm)
    rw [e]
    exact Parametric.sections hm hi
  refine (integrable_const ‖C‖).mono' hs.aestronglyMeasurable ?_
  filter_upwards [hb] with s hs'
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he s, hs'] with z he' hz
  rwa [← he']

end Sections

theorem mixed_integral {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {X : Z → Ω → ℝ} {H : Z → ℝ≥0 → Ω → ℝ → ℝ} {G : ℝ≥0 → Ω → ℝ → ℝ} {Y : Ω → ℝ}
    (h : ∀ s, Mixed N S K (X s) (H s)) (hx : Measurable (Function.uncurry X))
    (hh : Measurable (fun p : Z × Ω × ℝ≥0 × ℝ => H p.1 p.2.2.1 p.2.1 p.2.2.2))
    (hg : Mixed N S K Y G)
    (hb : ∀ᵐ s ∂ν, ∀ t ω y, ‖H s t ω y‖ ≤ ‖G t ω y‖) :
    Mixed N S K (fun ω => ∫ s, X s ω ∂ν) (fun t ω y => ∫ s, H s t ω y ∂ν) := by
  choose A hA hB hD using h
  obtain ⟨C,_,hC,hE⟩ := hg
  let L := (elementary a P F).topologicalClosure
  have hm : Measurable (fun z : Z × Ω × Stable.Point => stamped K (H z.1) z.2) :=
    (hh.comp (show Measurable (fun z : Z × Ω × Stable.Point =>
      (z.1,z.2.1,z.2.2.1,z.2.2.2.1)) by fun_prop)).mul
        ((cut_meas K).comp (by fun_prop : Measurable (fun z : Z × Ω × Stable.Point => z.2.2.2.2)))
  have h₁ : Integrable (fun s => (A s).1.val) ν := by
    refine section_int (H := fun s => stamped K (H s)) hm hB (C := C.1.val) ?_
    filter_upwards [hb] with s hs
    filter_upwards [hC] with z hz
    rw [← hz,stamped,stamped,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hs _ _ _) (norm_nonneg _)
  have h₂ : Integrable (fun s => (A s).2) ν := by
    refine section_int (H := fun s => unmarked (H s)) hh hD (C := C.2) ?_
    filter_upwards [hb] with s hs
    filter_upwards [hE] with z hz
    rw [← hz]
    exact hs _ _ _
  have h₃ : Integrable (fun s => (A s).1) ν := by
    have hp := L.orthogonalProjectionOnto.integrable_comp h₁
    convert hp using 1
    exact funext fun s => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A s).1).symm
  have ha : Integrable A ν := h₃.prodMk h₂
  let J : Coords a P F S →L[ℝ] L := ContinuousLinearMap.fst _ _ _
  let R : Coords a P F S →L[ℝ] Lp ℝ 2 (P.prod S.area) := ContinuousLinearMap.snd _ _ _
  refine ⟨∫ s, A s ∂ν,?_,?_,?_⟩
  · have e := Parametric.integral_ae ((eval N S K).integrable_comp ha) hx hA
    rw [(eval N S K).integral_comp_comm ha] at e
    exact e
  · have e := Parametric.integral_ae ((L.subtypeL.comp J).integrable_comp ha) hm hB
    rw [(L.subtypeL.comp J).integral_comp_comm ha] at e
    filter_upwards [e] with z hz
    rw [stamped,← integral_mul_const]
    exact hz
  · have e := Parametric.integral_ae (R.integrable_comp ha) hh hD
    rw [R.integral_comp_comm ha] at e
    exact e

end Unified.Laplace30.DualOrder.Mesh
