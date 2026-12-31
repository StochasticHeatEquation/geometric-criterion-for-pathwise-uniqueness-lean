import TriHeatMain
import Mathlib.Probability.Kernel.CompProdEqIff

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

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem CausalLimit.fibre_driver (l : CausalLimit P F a γ u Q₀ R κ)
    (j : Joint (twice P) f₀ V₀ A B Q₀ φ) (mr : Measurable R)
    {S : Ω → Δ} (ms : Measurable S) (hr : R =ᵐ[twice P] S ∘ Triangle.second P) :
    ∀ᵐ x ∂P, (κ x).map Prod.snd = P.map S := by
  let π := fun z : Twice P => (Triangle.first P z,Triangle.second P z)
  have law : MeasurePreserving π (twice P) (P.prod P) := by
    have hm := (first_law P).measurable.prodMk (second_law P).measurable
    refine ⟨hm,?_⟩
    ext C hc
    rw [Measure.map_apply hm hc]
    rfl
  have hp : Measurable (fun z => (unfst P z,recordRead R z)) :=
    (marginal j).measurable.prodMk (measurable_snd.prodMk (mr.comp measurable_fst))
  have me : Measurable (fun z => (Triangle.first P z,R z)) :=
    (first_law P).measurable.prodMk mr
  have eq : (twice P).map (fun z => (Triangle.first P z,R z)) = P.prod (P.map S) := by
    have e := Measure.map_prod_map P P measurable_id ms
    rw [Measure.map_id] at e
    refine Eq.trans ?_ ((congrArg (Measure.map (Prod.map id S)) law.map_eq).trans e.symm)
    rw [Measure.map_map (measurable_id.prodMap ms) law.measurable]
    apply Measure.map_congr
    filter_upwards [hr] with z hz
    exact Prod.ext rfl hz
  let : IsProbabilityMeasure (P.map S) := ⟨by rw [Measure.map_apply ms MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have h : P ⊗ₘ (κ.map Prod.snd) = P ⊗ₘ Kernel.const Ω (P.map S) := by
    rw [Measure.compProd_const,Measure.compProd_map measurable_snd,l.joint,
      Measure.map_map (measurable_id.prodMap measurable_snd) hp,← eq]
    exact (Measure.map_map me measurable_fst (μ:=Q₀)).symm.trans
      (congrArg (Measure.map (fun z => (Triangle.first P z,R z))) j.old_law)
  filter_upwards [Kernel.ae_eq_of_compProd_eq h] with x hx
  rw [← Kernel.map_apply κ measurable_snd,hx]
  rfl


end SHEUnified.TriHeat
end
