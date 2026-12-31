import Unified.Local16.AncestorAsymptotic14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

/-- Exactly the original physical U_i and π_{s_i}(B_i), under the
original time-2 mass bias. -/
def physicalAncestorObs (P : Measure Ω) (X Y : Paths.Process Ω)
    (t : ℝ≥0) (M y L k C₃ : ℝ) (i : ℕ) :=
  let s := t-(h i).toNNReal
  ∫ w in {w | Unified.Laplace30.heatLevel y (h i) k (Y s w) ≤ C₃},
    (normalized X Y s ((Metric.ball y (L*r i)).indicator 1) w).toReal
      ∂Bias.law P (ratio X Y M) 2

/-- The actual physical output of the canonical finite label argument.
The time-t canonical bias agrees with the original time-2 bias on
these past normalized observations, via the true mass martingale. -/
theorem ancestorObs_physical (hf : Measurable f) (p : FM × FM)
    (t : ℝ≥0) (ht : t ≤ 2) {M : ℝ} (hM : 0 < M) (y L k C₃ : ℝ) (i : ℕ)
    {a γ : ℝ} {b : SHEClosed.Conditional.Scheme a} {d : ClockRoot.Driver P F a}
    (hX : SchemePath d b γ p.2 X u) (hY : SchemePath d b γ p.1 Y v)
    (hadX : Adapted F X) (hadY : Adapted F Y) {record : Ω → E}
    (hrecord : MeasurePreserving record P ρ)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w)
    (hord : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) :
    ancestorObs ρ f p t M y L k C₃ i = physicalAncestorObs P X Y t M y L k C₃ i := by
  let s := t-(h i).toNNReal
  let B := Metric.ball y (L*r i)
  let A := {z : E | gridU f p t y k i z ≤ C₃}
  let A' := {w : Ω | Unified.Laplace30.heatLevel y (h i) k (Y s w) ≤ C₃}
  have hA : MeasurableSet A := measurableSet_le (Unified.Laplace30.heatLevel_meas
    (readState_meas hf p.1 s) (hp _) k y) measurable_const
  have hA' : MeasurableSet[F s] A' := by
    have hyM : Measurable[F s] (Y s) := hadY s
    letI : MeasurableSpace Ω := F s
    exact measurableSet_le (Unified.Laplace30.heatLevel_meas hyM (hp _) k y) measurable_const
  have hAeq : ∀ᵐ w ∂P, (record w ∈ A) ↔ w ∈ A' := by
    filter_upwards [hy] with w hw
    change Unified.Laplace30.heatLevel y (h i) k (readState f p.1 s (record w)) ≤ C₃ ↔ _
    rw [hw s]
    rfl
  have hm := regular_pair_ratio hX hY M
  have ht₁ : s ≤ t := tsub_le_self
  have ht₂ : s ≤ 2 := ht₁.trans ht
  have htcut := physical_cut_real hrecord hf p hx hy hord hadX hadY hM hm ht₁
    (show MeasurableSet B from measurableSet_ball) hA hA' hAeq
  have h2cut := physical_cut_real hrecord hf p hx hy hord hadX hadY hM hm ht₂
    (show MeasurableSet B from measurableSet_ball) hA hA' hAeq
  unfold ancestorObs physicalAncestorObs
  change (∫ z in A, (rootPi f p s B z).toReal ∂rootBias ρ f p t M) =
    ∫ w in A', (normalized X Y s (B.indicator 1) w).toReal ∂Bias.law P (ratio X Y M) 2
  rw [htcut,← h2cut]
  have hmap := physical_bias_map hrecord hf p hx hy hord 2 M
  have hmPi := (rootPi_meas hf p s (show MeasurableSet B from measurableSet_ball)).ennreal_toReal
  rw [← integral_indicator hA,← integral_indicator (F.le s A' hA'),← hmap.map_eq,
    integral_map hmap.measurable.aemeasurable (hmPi.indicator hA).aestronglyMeasurable]
  have habs : Bias.law P (ratio X Y M) 2 ≪ P := withDensity_absolutelyContinuous _ _
  apply integral_congr_ae
  filter_upwards [hAeq.filter_mono habs.ae_le,
    (physical_rootPi p hx hy hord s (show MeasurableSet B from measurableSet_ball)).filter_mono habs.ae_le]
    with w hw hPi
  by_cases ha : record w ∈ A
  · rw [indicator_of_mem ha,indicator_of_mem (hw.mp ha),hPi]
  · rw [indicator_of_notMem ha,indicator_of_notMem (fun h => ha (hw.mpr h))]

#print axioms ancestorObs_physical
end Unified.Local16.Ancestor14
