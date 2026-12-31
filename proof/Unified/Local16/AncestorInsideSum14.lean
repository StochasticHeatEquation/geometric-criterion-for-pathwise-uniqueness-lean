import Unified.Local16.AncestorInside14
import Unified.Laplace30.PairCost

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

theorem gridCut_actual {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (n : ℕ) (hi : n < N-2) :
    cutTime (gridStart t) (gridDur N t) n = t-(h (n+3)).toNNReal := by
  rw [gridCut_eq hn n hi.le,Unified.AncestorWiener.clock,Exterior.grid,if_pos (by omega)]

theorem gridRem_actual {N : ℕ} {t : ℝ≥0} (ht : h 3 < (t:ℝ))
    (n : ℕ) (hi : n < N-2) : gridRem N t n = (h (n+3)).toNNReal := by
  rw [gridRem,Unified.AncestorWiener.clock,Exterior.grid,if_pos (by omega)]
  exact tsub_tsub_cancel_of_le
    (Real.toNNReal_le_iff_le_coe.mpr ((anti (by omega : 3 ≤ n+3)).trans ht.le))

/-- Physical lower backward height at the actual paper grid cut. -/
def gridU (f : Reader E) (p : FM × FM) (t : ℝ≥0) (y k : ℝ) (i : ℕ) (z : E) :=
  Unified.Laplace30.heatLevel y (h i) k (readState f p.1 (t-(h i).toNNReal) z)

def lowHistory (n : ℕ) (y k C : ℝ) : Set History :=
  {H | Unified.Laplace30.heatLevel y (h (n+3)) k (H n 0) ≤ C}

theorem lowHistory_meas (n : ℕ) (y k C : ℝ) : MeasurableSet (lowHistory n y k C) :=
  measurableSet_le (Unified.Laplace30.heatLevel_meas
    ((measurable_pi_apply 0).comp (measurable_pi_apply n)) (hp _) k y) measurable_const

theorem grid_low_history (hf : Measurable f) (hzero : ReaderInitial ρ f)
    (p : FM × FM) {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (y L k C : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n : ℕ) (hi : n < N-2) :
    ∀ᵐ z ∂ρ, (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
      (initHistory f p (gridStart t)) init.g n z ∈ lowHistory n y k C) ↔
       gridU f p t y k (n+3) z ≤ C := by
  filter_upwards [init_endpoints hf hzero p (gridStart t) init
    (Unified.AncestorWiener.region y L) (fun _ => measurableSet_ball) (gridDur N t) kit n]
    with z hz
  change Unified.Laplace30.heatLevel y (h (n+3)) k
    (historySeq _ _ kit (initHistory f p (gridStart t)) init.g n z n 0) ≤ C ↔ _
  rw [hz.1,gridCut_actual hn n hi]
  rfl

/-- All parents' inside increments at one real cut sum to the original
ordered pair's gap on the very same ball, with exact total likelihood. -/
theorem grid_inside_gap_sum (hf : RepresentsFamily sol ρ K f) (hzero : ReaderInitial ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (y L : ℝ) (init : ShiftKit ρ f (gridStart t))
    (kit : ∀ n, ShiftKit ρ f (gridDur N t n)) (n : ℕ) (hi : n < N-2) :
    ∀ᵐ z ∂ρ, (∑ j ∈ Finset.range (2^n), (gap (rowEdge
      (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g n z) n j)).toMeasure.real
          (Unified.AncestorWiener.region y L n)) =
      (gap (rootPair f p (t-(h (n+3)).toNNReal) z)).toMeasure.real (Unified.AncestorWiener.region y L n) := by
  let B := Unified.AncestorWiener.region y L
  let d := gridDur N t
  let H := initHistory f p (gridStart t)
  let U := historySeq B d kit H init.g
  filter_upwards [historySeq_order hf B (fun _ => measurableSet_ball) d kit
      (initHistory_meas hf.measurable p (gridStart t)) init.preserving
      (initHistory_indep p _ init) (initHistory_order hf p ho _) n,
    init_endpoints hf.measurable hzero p (gridStart t) init B (fun _ => measurableSet_ball) d kit n,
    hf.ordered p.1 p.2 ho] with z hord he hroot
  change (∑ j ∈ Finset.range (2^n), (gap (U n z n j,U n z n (j+1))).toMeasure.real (B n)) = _
  have e1 : U n z n 0 = readState f p.1 (cutTime (gridStart t) d n) z := he.1
  have e2 : U n z n (2^n) = readState f p.2 (cutTime (gridStart t) d n) z := he.2
  rw [sum_gap_real (U n z n) (2^n) (B n) hord,e1,e2,gridCut_actual hn n hi]
  exact (gap_real (rootPair f p (t-(h (n+3)).toNNReal) z)
    (hroot (t-(h (n+3)).toNNReal)) _).symm

/-- Integrability of each actual parent gap restricted to the given
grid ball, derived rather than supposed. -/
theorem grid_inside_gap_int (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y L : ℝ) (init : ShiftKit ρ f (gridStart t))
    (kit : ∀ n, ShiftKit ρ f (gridDur N t n)) (n j : ℕ) (hj : j < 2^n) :
    Integrable (fun z => (gap (rowEdge
      (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g n z) n j)).toMeasure.real
          (Unified.AncestorWiener.region y L n)) ρ := by
  let B := Unified.AncestorWiener.region y L
  let d := gridDur N t
  let U := historySeq B d kit (initHistory f p (gridStart t)) init.g n
  have hU := historySeq_meas hf.measurable B (fun _ => measurableSet_ball) d kit
    (initHistory_meas hf.measurable p (gridStart t)) init.preserving n
  have hm := gap_meas.comp ((rowEdge_meas n j).comp hU)
  have hi := initHistory_mass_int hf hh p ho (gridStart t) (physical_start_pos ht) init
    B (fun _ => measurableSet_ball) d (gridDur_pos hn ht) kit n j hj
  refine hi.mono' ((Measure.measurable_coe (show MeasurableSet (B n) from measurableSet_ball)).comp
    (measurable_subtypeVal.comp hm)).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- The entire sum of actual inside-child terminal charges at one
physical grid cut, on the original low-density event. The uniform short
error is paid exactly once per parent (2^n parents). -/
theorem grid_inside_sum (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (hz : ReaderInitial ρ f) (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y L k C₃ : ℝ)
    {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n : ℕ) (hi : n < N-2)
    {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hs : ShortInput ρ f (Metric.ball y (r N)) ζ (gridRem N t n) κ e) :
    (∫ z in {z | gridU f p t y k (n+3) z ≤ C₃},
      ∑ j ∈ Finset.range (2^n), gridCharge p N t y L ζ m init kit (n+1) (2*j) z ∂ρ) ≤
      κ/m * (∫ z in {z | gridU f p t y k (n+3) z ≤ C₃},
        (gap (rootPair f p (t-(h (n+3)).toNNReal) z)).toMeasure.real
          (Unified.AncestorWiener.region y L n) ∂ρ) + (2^n:ℝ)*(e/m) := by
  let U := historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
    (initHistory f p (gridStart t)) init.g n
  let A := U ⁻¹' lowHistory n y k C₃
  let D := {z : E | gridU f p t y k (n+3) z ≤ C₃}
  let c (j : ℕ) := gridCharge p N t y L ζ m init kit (n+1) (2*j)
  let g (j : ℕ) (z : E) := (gap (rowEdge (U z) n j)).toMeasure.real (Unified.AncestorWiener.region y L n)
  let G (z : E) := (gap (rootPair f p (t-(h (n+3)).toNNReal) z)).toMeasure.real
    (Unified.AncestorWiener.region y L n)
  have hU := historySeq_meas hf.measurable (Unified.AncestorWiener.region y L)
    (fun _ => measurableSet_ball) (gridDur N t) kit (initHistory_meas hf.measurable p (gridStart t)) init.preserving n
  have hA : MeasurableSet A := hU (lowHistory_meas n y k C₃)
  have hD : MeasurableSet D := measurableSet_le (Unified.Laplace30.heatLevel_meas
    (readState_meas hf.measurable p.1 (t-(h (n+3)).toNNReal)) (hp _) _ _) measurable_const
  have hAD : ∀ᵐ z ∂ρ, (z ∈ A) ↔ z ∈ D := grid_low_history hf.measurable hz p hn y L k C₃ init kit n hi
  have event_eq (q : E → ℝ) : (∫ z in A,q z ∂ρ) = ∫ z in D,q z ∂ρ := by
    rw [← integral_indicator hA,← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hAD] with z hz
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem (hz.mp ha)]
    · rw [indicator_of_notMem ha,indicator_of_notMem (fun hd => ha (hz.mpr hd))]
  have hc (j : ℕ) : Integrable (c j) ρ := gridCharge_int hf.measurable p N t y L hζ hm init kit _ _
  have hg (j : ℕ) (hj : j ∈ Finset.range (2^n)) : Integrable (g j) ρ :=
    grid_inside_gap_int hf hh p ho hn ht y L init kit n j (Finset.mem_range.mp hj)
  have hsum := Finset.sum_le_sum (s:=Finset.range (2^n)) (fun j hj =>
    grid_inside_short hf hh p ho hn ht y L hζ hm init kit n j hi (Finset.mem_range.mp hj)
      hκ he hs (lowHistory n y k C₃) (lowHistory_meas n y k C₃))
  change (∑ j ∈ Finset.range (2^n), ∫ z in A,c j z ∂ρ) ≤
    ∑ j ∈ Finset.range (2^n), (κ/m * (∫ z in A,g j z ∂ρ) + e/m) at hsum
  rw [← integral_finsetSum _ (fun j _ => (hc j).integrableOn),
    Finset.sum_add_distrib,← Finset.mul_sum,
    ← integral_finsetSum _ (fun j hj => (hg j hj).integrableOn),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have heq : (∫ z in A, ∑ j ∈ Finset.range (2^n),g j z ∂ρ) =
      ∫ z in A,G z ∂ρ :=
    integral_congr_ae (ae_restrict_of_ae (grid_inside_gap_sum hf hz p ho hn y L init kit n hi))
  rw [heq,event_eq _,event_eq _] at hsum
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hsum

#print axioms gridCut_actual
#print axioms gridRem_actual
#print axioms grid_low_history
#print axioms grid_inside_gap_sum
#print axioms grid_inside_gap_int
#print axioms grid_inside_sum
end Unified.Local16.Ancestor14
