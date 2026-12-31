import TriHeatEvents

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
theorem product_sets {s : ℝ≥0} {C : Set (Twice P)}
    (hc : MeasurableSet[base P F s] C) {g : Ω → ℝ} (hg : Measurable g)
    (ig : Integrable g P) :
    (∫ z in C, (g ∘ Triangle.first P) z ∂twice P) =
    ∫ y, ∫ x in {x | (x,y) ∈ (show Set (Ω × Ω) from C)}, g x ∂P ∂P := by
  let U : Set (Ω × Ω) := C
  have hu : MeasurableSet U := by
    change MeasurableSet[(m.prod m)] U
    exact (sup_le_sup (MeasurableSpace.comap_mono (g:=Prod.fst) (F.le s))
      (MeasurableSpace.comap_mono (g:=Prod.snd) (F.le s))) U hc
  let π := fun z : Twice P => (Triangle.first P z,Triangle.second P z)
  have law : MeasurePreserving π (twice P) (P.prod P) := by
    have hm := (first_law P).measurable.prodMk (second_law P).measurable
    refine ⟨hm,?_⟩
    ext B hb
    rw [Measure.map_apply hm hb]
    rfl
  change (∫ z in π ⁻¹' U, (g ∘ Prod.fst) (π z) ∂twice P) = _
  rw [← setIntegral_map hu (hg.comp measurable_fst).aestronglyMeasurable
    law.measurable.aemeasurable,law.map_eq,← integral_indicator hu,
    integral_prod_symm (U.indicator (g ∘ Prod.fst)) ((ig.comp_fst P).indicator hu)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  exact integral_indicator (f:=g) (μ:=P) (measurable_prodMk_right (y:=y) hu)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem base_predict {s : ℝ≥0} {g h : Ω → ℝ}
    (mg : Measurable g) (ig : Integrable g P) (mh : Measurable[F s] h)
    (ih : Integrable h P) (eq : h =ᵐ[P] P[g | F s]) :
    (h ∘ Triangle.first P) =ᵐ[twice P]
      (twice P)[g ∘ Triangle.first P | completed (twice P) (base P F) s] := by
  have ph : Measurable[completed (twice P) (base P F) s] (h ∘ Triangle.first P) :=
    mh.comp (Measurable.of_comap_le (le_trans le_sup_left (le_aug _ _)))
  refine ae_eq_condExp_of_forall_setIntegral_eq ((completed (twice P) (base P F)).le s)
    ((first_law P).integrable_comp mg.aestronglyMeasurable |>.mpr ig)
    (fun _ _ _ => ((first_law P).integrable_comp
      (mh.mono (F.le s) le_rfl).aestronglyMeasurable |>.mpr ih).integrableOn)
    ?_ ph.stronglyMeasurable.aestronglyMeasurable
  intro C hC _
  obtain ⟨D,hd,he⟩ := hC
  rw [setIntegral_congr_set he,setIntegral_congr_set (f:=g ∘ Triangle.first P) he,
    product_sets hd (mh.mono (F.le s) le_rfl) ih,product_sets hd mg ig]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hset : MeasurableSet[F s] {x | (x,y) ∈ (show Set (Ω × Ω) from D)} := by
    let : MeasurableSpace Ω := F s
    exact measurable_prodMk_right (y:=y) (show MeasurableSet[(F s).prod (F s)] D from hd)
  exact Eq.trans (integral_congr_ae (ae_restrict_of_ae eq)) (setIntegral_condExp (F.le s) ig hset)

end SHEUnified.TriHeat
end
