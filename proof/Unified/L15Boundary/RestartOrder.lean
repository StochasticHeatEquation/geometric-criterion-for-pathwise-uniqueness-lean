import Unified.L15Boundary.EditedPaths

/-! Integrate the fixed-start order property under the genuine product
law. No universal exceptional set over states is needed. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {C : Set Ω} {r : ℝ≥0} {X : Paths.Process Ω} {μ : State}
    {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {N : Ω → E} {ρ : Measure E}
    [IsProbabilityMeasure ρ] {f : Reader E} {K : Laws E} {sol : Family E}
    {θ η : Ω → Ω}

theorem ordered_states_meas :
    MeasurableSet {x : State × State | x.2.toMeasure ≤ x.1.toMeasure} := by
  let constant : State → Cad := fun z => ⟨fun _ => z,IsCadlag.const⟩
  have hc : Measurable constant := by
    have hm : Measurable (fun z : State => fun _ : ℝ≥0 => z) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    exact hm.subtype_mk (h := fun z => (constant z).property)
  have hm : Measurable (fun x : State × State => (constant x.2,constant x.1)) :=
    (hc.comp measurable_snd).prodMk (hc.comp measurable_fst)
  have hs := hm dom_meas
  have eq : {x : State × State | x.2.toMeasure ≤ x.1.toMeasure} =
      (fun x : State × State => (constant x.2,constant x.1)) ⁻¹'
        {z : Cad × Cad | Dom z.1.val z.2.val} := by
    ext x
    exact ⟨fun h _ => h,fun h => h 0⟩
  rw [eq]
  exact hs

theorem Physical.order (law : Physical P F r μ X N ρ f)
    (reader : RepresentsFamily sol ρ K f)
    (one : Edit P F r N C θ) (two : Edit P F r N C η)
    (initial : ∀ᵐ w ∂P.restrict C, (X r (η w)).toMeasure ≤ (X r (θ w)).toMeasure) :
    ∀ᵐ w ∂P.restrict C, ∀ v, (X (r+v) (η w)).toMeasure ≤ (X (r+v) (θ w)).toMeasure := by
  let ξ := starts C X r θ η
  have mx : Measurable[F r] ξ :=
    (one.exit_meas law.exit).prodMk (two.exit_meas law.exit)
  have mx' := mx.mono (F.le r) le_rfl
  have init : ∀ᵐ z ∂(P.restrict C).map ξ, z.2.toMeasure ≤ z.1.toMeasure := by
    apply (ae_map_iff mx'.aemeasurable ordered_states_meas).mpr
    filter_upwards [initial,ae_restrict_mem (F.le r _ one.cut)] with w h hw
    simpa only [ξ,starts,exitAt,indicator_of_mem hw] using h
  let check := fun z : (State × State) × E =>
    Dom (f (z.1.2,z.2)).val (f (z.1.1,z.2)).val
  have meas : MeasurableSet {z | check z} := by
    have pair : Measurable (fun z : (State × State) × E =>
        (f (z.1.2,z.2),f (z.1.1,z.2))) :=
      (reader.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk
        (reader.measurable.comp (measurable_fst.fst.prodMk measurable_snd))
    exact pair dom_meas
  have along : ∀ᵐ z ∂((P.restrict C).map ξ).prod ρ, check z := by
    apply (Measure.ae_prod_iff_ae_ae meas).mpr
    filter_upwards [init] with z h
    exact reader.ordered z.2 z.1 h
  rw [← law.input.joint (F.le r) mx one.cut] at along
  have pull := (ae_map_iff (mx'.prodMk law.input.meas).aemeasurable meas).mp along
  filter_upwards [pull,law.edited one,law.edited two] with w ord first second v
  rw [← first.2 v,← second.2 v]
  exact ord v

/-- The trajectories actually used by detection, extended by zero off
the starting event on the original probability space. -/
def afterCut (C : Set Ω) (X : Paths.Process Ω) (r : ℝ≥0) (θ : Ω → Ω) : Paths.Process Ω :=
  fun v => C.indicator (fun w => X (r+v) (θ w))

theorem afterCut_zero (C : Set Ω) (X : Paths.Process Ω) (r : ℝ≥0) (θ : Ω → Ω) :
    afterCut C X r θ 0 = exitAt C X r θ := by
  simp only [afterCut,add_zero,exitAt]

theorem afterCut_off {w : Ω} (hw : w ∉ C) (v : ℝ≥0) :
    afterCut C X r θ v w = 0 := indicator_of_notMem hw _

/-- Same physical two paths, with unrestricted elapsed times and all
ordered inequalities on a single event. -/
structure OrderedRestart (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0) (C : Set Ω)
    (μ : State) (X : Paths.Process Ω) (θ η : Ω → Ω) (N : Ω → E) (ρ : Measure E)
    (f : Reader E) : Prop where
  cut : MeasurableSet[F r] C
  start : Measurable[F r] (starts C X r θ η)
  joint : ConditionalPair P F r C μ X θ η ρ f
  paired : ∀ᵐ w ∂P.restrict C, ∀ v,
    (f (exitAt C X r θ w,N w)).val v = afterCut C X r θ v w ∧
    (f (exitAt C X r η w,N w)).val v = afterCut C X r η v w
  order : ∀ᵐ w ∂P, ∀ v, (afterCut C X r η v w).toMeasure ≤ (afterCut C X r θ v w).toMeasure

theorem Physical.orderedRestart (law : Physical P F r μ X N ρ f)
    (reader : RepresentsFamily sol ρ K f)
    (one : Edit P F r N C θ) (two : Edit P F r N C η)
    (initial : ∀ᵐ w ∂P.restrict C, (X r (η w)).toMeasure ≤ (X r (θ w)).toMeasure) :
    OrderedRestart P F r C μ X θ η N ρ f := by
  refine ⟨one.cut,(one.exit_meas law.exit).prodMk (two.exit_meas law.exit),
    law.joint reader.measurable one two,?_,?_⟩
  · filter_upwards [law.edited one,law.edited two,ae_restrict_mem (F.le r _ one.cut)]
      with w a b hw v
    simp only [afterCut,indicator_of_mem hw]
    exact ⟨a.2 v,b.2 v⟩
  · have order := (ae_restrict_iff' (F.le r _ one.cut)).mp
      (law.order reader one two initial)
    filter_upwards [order] with w h v
    by_cases hw : w ∈ C
    · simpa only [afterCut,indicator_of_mem hw] using h hw v
    · simp only [afterCut_off hw,le_refl]

end SHEUnified.PairFive.Restart
