import Unified.Local16.AncestorPhysicalBias14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

/-- Real-valued version of the exact original likelihood change, for
normalized ball mass. Finite gap measures and rootPi≤1 suffice, so no
new integrability input is required. -/
theorem physical_cut_real {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hf : Measurable f) (p : FM × FM)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (N w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (N w) = Y t w)
    (hord : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (hadX : Adapted F X) (hadY : Adapted F Y) {M : ℝ} (hM : 0 < M)
    (hmart : Martingale (ratio X Y M) F P)
    {s T : ℝ≥0} (hst : s ≤ T) {B : Set ℝ} (hB : MeasurableSet B)
    {A : Set E} (hA : MeasurableSet A) {A' : Set Ω} (hA' : MeasurableSet[F s] A')
    (heA : ∀ᵐ w ∂P, (N w ∈ A) ↔ w ∈ A') :
    (∫ z in A, (rootPi f p s B z).toReal ∂rootBias ρ f p T M) =
      M⁻¹ * (∫ z in A, (gap (rootPair f p s z)).toMeasure.real B ∂ρ) := by
  have he := congrArg ENNReal.toReal
    (physical_cut_normalized hN hf p hx hy hord hadX hadY hM hmart hst hB hA hA' heA)
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hM.le] at he
  have hp : Measurable (fun z => (rootPi f p s B z).toReal) :=
    (rootPi_meas hf p s hB).ennreal_toReal
  have hgap : Measurable (fun z => (gap (rootPair f p s z)).toMeasure B) :=
    (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp
      (gap_meas.comp ((readPair_meas hf s).comp measurable_prodMk_left)))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hp.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
    hgap.ennreal_toReal.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_toReal ((rootPi_le_one p s B _).trans_lt ENNReal.one_lt_top).ne,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact he

/-- The final per-cut charge bound in the paper's actual mass-biased
π_s expectation (rather than ordinary unnormalized gap). -/
theorem grid_inside_sum_bias (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (hz : ReaderInitial ρ f) (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y L k C₃ : ℝ)
    {ζ M : ℝ} (hζ : 0 < ζ) (hM : 0 < M)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n : ℕ) (hi : n < N-2)
    {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hs : ShortInput ρ f (Metric.ball y (r N)) ζ (gridRem N t n) κ e)
    {a γ : ℝ} {b : SHEClosed.Conditional.Scheme a} {d : ClockRoot.Driver P F a}
    (hX : SchemePath d b γ p.2 X u) (hY : SchemePath d b γ p.1 Y v)
    (hadX : Adapted F X) (hadY : Adapted F Y)
    {record : Ω → E} (hrecord : MeasurePreserving record P ρ)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w)
    (hord : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) :
    (∫ z in {z | gridU f p t y k (n+3) z ≤ C₃},
      ∑ j ∈ Finset.range (2^n), gridCharge p N t y L ζ M init kit (n+1) (2*j) z ∂ρ) ≤
      κ * (∫ z in {z | gridU f p t y k (n+3) z ≤ C₃},
        (rootPi f p (t-(h (n+3)).toNNReal) (Unified.AncestorWiener.region y L n) z).toReal
          ∂rootBias ρ f p t M) + (2^n:ℝ)*(e/M) := by
  let s := t-(h (n+3)).toNNReal
  let B := Unified.AncestorWiener.region y L n
  let A := {z : E | gridU f p t y k (n+3) z ≤ C₃}
  let A' := {w : Ω | Unified.Laplace30.heatLevel y (h (n+3)) k (Y s w) ≤ C₃}
  have hA : MeasurableSet A := measurableSet_le (Unified.Laplace30.heatLevel_meas
    (readState_meas hf.measurable p.1 s) (hp _) k y) measurable_const
  have hA' : MeasurableSet[F s] A' := by
    have hyM : Measurable[F s] (Y s) := hadY s
    letI : MeasurableSpace Ω := F s
    exact measurableSet_le (Unified.Laplace30.heatLevel_meas hyM (hp _) k y) measurable_const
  have hAeq : ∀ᵐ w ∂P, (record w ∈ A) ↔ w ∈ A' := by
    filter_upwards [hy] with w hw
    change Unified.Laplace30.heatLevel y (h (n+3)) k (readState f p.1 s (record w)) ≤ C₃ ↔ _
    rw [hw s]
    rfl
  have hcut := physical_cut_real hrecord hf.measurable p hx hy hord hadX hadY hM
    (regular_pair_ratio hX hY M) (show s ≤ t from tsub_le_self)
    (show MeasurableSet B from measurableSet_ball) hA hA' hAeq
  have hsum := grid_inside_sum hf hh hz p ho hn ht y L k C₃ hζ hM init kit n hi hκ he hs
  refine hsum.trans_eq ?_
  rw [hcut]
  ring

#print axioms physical_cut_real
#print axioms grid_inside_sum_bias
end Unified.Local16.Ancestor14
