import Unified.Local16.AncestorGridCharge14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

def insideEdge (B : Set ℝ) (n j : ℕ) (H : History) : FM × FM :=
  splitEdge B (rowEdge H n j) false

theorem insideEdge_meas {B : Set ℝ} (hB : MeasurableSet B) (n j : ℕ) :
    Measurable (insideEdge B n j) :=
  (splitEdge_meas hB false).comp (rowEdge_meas n j)

theorem insideEdge_gap_real {B : Set ℝ} (hB : MeasurableSet B) (H : History)
    (n j : ℕ) (ho : (H n j).toMeasure ≤ (H n (j+1)).toMeasure) :
    (gap (insideEdge B n j H)).toMeasure.real univ = (gap (rowEdge H n j)).toMeasure.real B := by
  rw [insideEdge,splitEdge_gap hB _ ho false]
  change ((gap (rowEdge H n j)).toMeasure.restrict B).real univ = _
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rfl

/-- The inside child at the next grid point has precisely the same
terminal charge as restarting the parent inside restriction immediately.
This equality supplies the original short-Laplace charge bound. -/
theorem grid_inside_restart (hf : Measurable f) (p : FM × FM)
    {N : ℕ} {t : ℝ≥0} (y L ζ m : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) (hn : n < N-2) :
    ∀ᵐ z ∂ρ, gridCharge p N t y L ζ m init kit (n+1) (2*j) z =
      edgeWeight (Metric.ball y (r N)) ζ m (readPair f
        (insideEdge (Unified.AncestorWiener.region y L n) n j
          (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
            (initHistory f p (gridStart t)) init.g n z)) (noiseSeq (gridDur N t) kit init.g n z)
        (gridRem N t n)) := by
  let B := Unified.AncestorWiener.region y L
  let d := gridDur N t
  let H := initHistory f p (gridStart t)
  let U := historySeq B d kit H init.g n
  let Z := noiseSeq d kit init.g n
  let v := insideEdge (B n) n j
  have hU := historySeq_meas hf B (fun _ => measurableSet_ball) d kit
    (initHistory_meas hf p (gridStart t)) init.preserving n
  have hZ := noiseSeq_preserving d kit init.preserving n
  have hUZ := historySeq_indep hf B (fun _ => measurableSet_ball) d kit
    (initHistory_meas hf p (gridStart t)) init.preserving (initHistory_indep p (gridStart t) init) n
  have hv : Measurable v := insideEdge_meas measurableSet_ball n j
  have hv1 : Measurable (fun V : History => (v V).1) := measurable_fst.comp hv
  have hv2 : Measurable (fun V : History => (v V).2) := measurable_snd.comp hv
  have h1 := random_reader_restart hf (hv1.comp hU) hZ (hUZ.comp hv1 measurable_id)
    (d n) (kit n).g (kit n).preserving.measurable (kit n).restart
  have h2 := random_reader_restart hf (hv2.comp hU) hZ (hUZ.comp hv2 measurable_id)
    (d n) (kit n).g (kit n).preserving.measurable (kit n).restart
  filter_upwards [h1,h2] with z hw1 hw2
  have e1 := congrArg (fun x : Cad => x.val (gridRem N t (n+1))) hw1
  have e2 := congrArg (fun x : Cad => x.val (gridRem N t (n+1))) hw2
  unfold gridCharge futureCharge
  rw [show (2*j) = childIndex j false from rfl,history_child_edge B d kit H init.g n j false z]
  change edgeWeight _ ζ m
      (readState f ((readPair f (v (U z)) (Z z) (d n)).1) (gridRem N t (n+1)) ((kit n).g (Z z)),
       readState f ((readPair f (v (U z)) (Z z) (d n)).2) (gridRem N t (n+1)) ((kit n).g (Z z))) =
      edgeWeight _ ζ m (readPair f (v (U z)) (Z z) (gridRem N t n))
  rw [gridRem_step n hn]
  change edgeWeight _ ζ m
      (readState f (readState f (v (U z)).1 (d n) (Z z)) (gridRem N t (n+1)) ((kit n).g (Z z)),
       readState f (readState f (v (U z)).2 (d n) (Z z)) (gridRem N t (n+1)) ((kit n).g (Z z))) =
      edgeWeight _ ζ m (readState f (v (U z)).1 (d n+gridRem N t (n+1)) (Z z),
        readState f (v (U z)).2 (d n+gridRem N t (n+1)) (Z z))
  exact congrArg (edgeWeight _ ζ m) (Prod.ext e1.symm e2.symm)

/-- Single real parent contribution on any measurable past-history event.
The only analytic input is the original short-Laplace inequality for
the actual terminal test, and its exact uniform additive error. -/
theorem grid_inside_short (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y L : ℝ)
    {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) (hn' : n < N-2) (hj : j < 2^n)
    {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hs : ShortInput ρ f (Metric.ball y (r N)) ζ (gridRem N t n) κ e)
    (A : Set History) (hA : MeasurableSet A) :
    (∫ z in (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g n) ⁻¹' A,
      gridCharge p N t y L ζ m init kit (n+1) (2*j) z ∂ρ) ≤
      κ/m * (∫ z in (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g n) ⁻¹' A,
      (gap (rowEdge (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
       (initHistory f p (gridStart t)) init.g n z) n j)).toMeasure.real (Unified.AncestorWiener.region y L n) ∂ρ) + e/m := by
  let B := Unified.AncestorWiener.region y L
  let d := gridDur N t
  let H := initHistory f p (gridStart t)
  let U := historySeq B d kit H init.g n
  let Z := noiseSeq d kit init.g n
  let v := insideEdge (B n) n j
  have hU := historySeq_meas hf.measurable B (fun _ => measurableSet_ball) d kit
    (initHistory_meas hf.measurable p (gridStart t)) init.preserving n
  have hZ := noiseSeq_preserving d kit init.preserving n
  have hUZ := historySeq_indep hf.measurable B (fun _ => measurableSet_ball) d kit
    (initHistory_meas hf.measurable p (gridStart t)) init.preserving (initHistory_indep p (gridStart t) init) n
  have hv : Measurable v := insideEdge_meas measurableSet_ball n j
  have hord : ∀ᵐ z ∂ρ, (U z n j).toMeasure ≤ (U z n (j+1)).toMeasure :=
    (historySeq_order hf B (fun _ => measurableSet_ball) d kit
      (initHistory_meas hf.measurable p (gridStart t)) init.preserving (initHistory_indep p _ init)
      (initHistory_order hf p ho _) n).mono fun z hz => hz j hj
  have hvord : ∀ᵐ z ∂ρ, (v (U z)).1.toMeasure ≤ (v (U z)).2.toMeasure :=
    hord.mono fun z hz => splitEdge_order (B n) (rowEdge (U z) n j) hz false
  have hpMass : Integrable (fun z => (gap (rowEdge (U z) n j)).toMeasure.real univ) ρ :=
    initHistory_mass_int hf hh p ho (gridStart t) (physical_start_pos ht) init B
      (fun _ => measurableSet_ball) d (gridDur_pos hn ht) kit n j hj
  have hvMass : Integrable (fun z => (gap (v (U z))).toMeasure.real univ) ρ := by
    refine hpMass.mono' ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp (gap_meas.comp (hv.comp hU)))).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hord] with z hz
    rw [Real.norm_of_nonneg measureReal_nonneg]
    change (gap (insideEdge (B n) n j (U z))).toMeasure.real univ ≤ _
    rw [insideEdge_gap_real (B:=B n) measurableSet_ball _ n j hz]
    exact measureReal_mono (subset_univ _)
  have h := history_short_charge hf.measurable measurableSet_ball hζ hm (gridRem N t n)
    hκ he hs hU hZ hUZ v hv hvord A hA hvMass
  have e1 : (∫ z in U ⁻¹' A, gridCharge p N t y L ζ m init kit (n+1) (2*j) z ∂ρ) =
    ∫ z in U ⁻¹' A, edgeWeight (Metric.ball y (r N)) ζ m (readPair f (v (U z)) (Z z) (gridRem N t n)) ∂ρ :=
      integral_congr_ae (ae_restrict_of_ae (grid_inside_restart hf.measurable p y L ζ m init kit n j hn'))
  have e2 : (∫ z in U ⁻¹' A, (gap (v (U z))).toMeasure.real univ ∂ρ) =
      ∫ z in U ⁻¹' A, (gap (rowEdge (U z) n j)).toMeasure.real (B n) ∂ρ :=
    integral_congr_ae (ae_restrict_of_ae (hord.mono fun z hz => insideEdge_gap_real (B:=B n) measurableSet_ball _ n j hz))
  change (∫ z in U ⁻¹' A, gridCharge p N t y L ζ m init kit (n+1) (2*j) z ∂ρ) ≤
    κ/m * (∫ z in U ⁻¹' A, (gap (rowEdge (U z) n j)).toMeasure.real (B n) ∂ρ) + e/m
  rw [e1,← e2]
  exact h

/-- Sum of the actual all-parent increments on a fixed measurable ball
telescopes to the original total gap on that ball. -/
theorem sum_gap_real (u : Row) (k : ℕ) (B : Set ℝ)
    (ho : ∀ i < k, (u i).toMeasure ≤ (u (i+1)).toMeasure) :
    ∑ j ∈ Finset.range k, (gap (u j,u (j+1))).toMeasure.real B =
      (u k).toMeasure.real B - (u 0).toMeasure.real B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (fun i hi => ho i (by omega)),gap_real _ (ho k (by omega)) B]
    ring

#print axioms grid_inside_restart
#print axioms grid_inside_short
#print axioms sum_gap_real
end Unified.Local16.Ancestor14
