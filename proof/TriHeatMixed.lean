import TriHeatBefore
import TriHeatKernel

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mixed_past (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    (hm : ∀ i, Measurable (path (V₀ (φ i))))
    {s t : ℝ≥0} (ht : t < s) {C : Set Ω} (hc : MeasurableSet C)
    {D : Set Space} (hd : MeasurableSet[seen (id : Space → Space) t] D)
    {E : Set (Twice P)} (he : MeasurableSet[productF P F t] E) :
    (∫ z in unfst P ⁻¹' C, (Prod.fst ⁻¹' E).indicator (ind D ∘ Prod.snd) z ∂Q₀) =
      ∫ z, weight P (F s) C (unfst P z) *
        (Prod.fst ⁻¹' E).indicator (ind D ∘ Prod.snd) z ∂Q₀ := by
  let g := weight P (F s) C ∘ Triangle.first P
  let w := E.indicator g
  have mE := (productF P F).le t _ he
  have mw : Measurable w :=
    (((weight_meas P (F s) C).mono (F.le s) le_rfl).comp
      (first_law P).measurable).indicator mE
  have bw (x) : w x ∈ Icc 0 1 := by
    by_cases h : x ∈ E
    · simpa only [w,indicator_of_mem h,g,Function.comp_apply] using
        weight_mem P (F s) C (Triangle.first P x)
    simp [w,h]
  have mid (i : ℕ) (b : SeqR →ᵇ ℝ) :
      (∫ x in (Triangle.first P ⁻¹' C) ∩ E, b (pastField t (path (V₀ (φ i)) x)) ∂twice P) =
      ∫ x, w x * b (pastField t (path (V₀ (φ i)) x)) ∂twice P := by
    let K := b ∘ pastField t ∘ path (V₀ (φ i))
    have mk : Measurable[productF P F t] K :=
      b.continuous.measurable.comp (visible (hx i) t)
    have ik : Integrable K (twice P) := Integrable.of_bound
      (mk.mono ((productF P F).le t) le_rfl).aestronglyMeasurable ‖b‖
      (ae_of_all _ fun z => b.norm_coe_le_norm _)
    have e := pre_tilt ht hc (mk.indicator he) (ik.indicator mE)
    rw [setIntegral_indicator mE] at e
    refine e.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    change g x * E.indicator K x = E.indicator g x * K x
    by_cases p : x ∈ E <;> simp [p]
  obtain ⟨U,hu,rfl⟩ := seen_le (Y:=id) t D hd
  have e := transfer_weight j.relative hm (pastField_cont t)
    (((first_law P).measurable hc).inter mE) mw bw mid hu
  rw [setIntegral_indicator (measurable_fst mE)]
  refine e.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  let D := (pastField t ∘ (id : Space → Space)) ⁻¹' U
  change E.indicator g z.1 * ind D z.2 =
    g z.1 * (Prod.fst ⁻¹' E).indicator (ind D ∘ Prod.snd) z
  by_cases p : z.1 ∈ E <;> simp [p]

end SHEUnified.TriHeat
end
