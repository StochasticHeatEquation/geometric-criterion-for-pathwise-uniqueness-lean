import Unified.Local16.AncestorInsideSum14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

theorem gridCharge_marginal (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (ht : 0 < t) (y L : ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    {A : Set E} (hA : MeasurableSet A) :
    (∫ z in A, ∑ j ∈ Finset.range (2^(N-2)), gridCharge p N t y L ζ m init kit (N-2) j z ∂ρ)
      ≤ ζ⁻¹ * (∫ z in A, payoff (Metric.ball y (r N)) ζ (readState f p.1 t z) ∂rootBias ρ f p t m) := by
  have e := integral_congr_ae (ae_restrict_of_ae (s:=A) (gridCharge_total hf.measurable p hn y L ζ m init kit))
  exact e.trans_le (rootCharge_marginal hf hh p ho t ht measurableSet_ball hζ hm hA)

def gridTerminalGap (p : FM × FM) (N : ℕ) (t : ℝ≥0) (y L : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (j : ℕ) (z : E) : FM :=
  gap (rowEdge (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g (N-2) z) (N-2) j)

theorem gridTerminalGap_meas (hf : Measurable f) (p : FM × FM) (N : ℕ) (t : ℝ≥0)
    (y L : ℝ) (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (j : ℕ) : Measurable (gridTerminalGap p N t y L init kit j) :=
  gap_meas.comp ((rowEdge_meas (N-2) j).comp (historySeq_meas hf _ (fun _ => measurableSet_ball)
    _ kit (initHistory_meas hf p (gridStart t)) init.preserving (N-2)))

/-- Terminal leaf weight dominated by its actual terminal ball gap,
in the nonnegative expectation form needed for Brownian route cost. -/
theorem gridCharge_gap_cost (hf : RepresentsFamily sol ρ K f) (hz : ReaderInitial ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (y L : ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (j : ℕ) (hj : j < 2^(N-2)) :
    ENNReal.ofReal (∫ z, gridCharge p N t y L ζ m init kit (N-2) j z ∂ρ) ≤
      ENNReal.ofReal (1/(m*ζ)) *
        (∫⁻ z, ∫⁻ x, (Metric.ball y (r N)).indicator 1 x
          ∂(gridTerminalGap p N t y L init kit j z).toMeasure ∂ρ) := by
  let B := Unified.AncestorWiener.region y L
  let d := gridDur N t
  let U := historySeq B d kit (initHistory f p (gridStart t)) init.g (N-2)
  let H := Metric.ball y (r N)
  let c := gridCharge p N t y L ζ m init kit (N-2) j
  let g := gridTerminalGap p N t y L init kit j
  have hc := gridCharge_int hf.measurable p N t y L hζ hm init kit (N-2) j
  have hc0 := gridCharge_nonneg hf p ho N t y L hζ hm init kit (N-2) j hj
  have hg := gridTerminalGap_meas hf.measurable p N t y L init kit j
  have hgH : Measurable (fun z => (g z).toMeasure H) :=
    (Measure.measurable_coe measurableSet_ball).comp (measurable_subtypeVal.comp hg)
  rw [ofReal_integral_eq_lintegral_ofReal hc hc0]
  change (∫⁻ z, ENNReal.ofReal (c z) ∂ρ) ≤ ENNReal.ofReal (1/(m*ζ)) *
    (∫⁻ z, ∫⁻ x, H.indicator 1 x ∂(g z).toMeasure ∂ρ)
  simp_rw [lintegral_indicator_one (show MeasurableSet H from measurableSet_ball)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gridCharge_terminal hf.measurable hz p hn y L ζ m init kit j,
    historySeq_order hf B (fun _ => measurableSet_ball) d kit
      (initHistory_meas hf.measurable p (gridStart t)) init.preserving (initHistory_indep p _ init)
      (initHistory_order hf p ho _) (N-2)] with z hc_eq ho_eq
  have ho' : (rowEdge (U z) (N-2) j).1.toMeasure ≤ (rowEdge (U z) (N-2) j).2.toMeasure :=
    ho_eq j hj
  have he := edgeWeight_le_mass H hζ hm (rowEdge (U z) (N-2) j) ho'
  have hc_eq' : c z = edgeWeight H ζ m (rowEdge (U z) (N-2) j) := hc_eq
  rw [hc_eq']
  apply (ENNReal.ofReal_le_ofReal he).trans_eq
  change ENNReal.ofReal ((g z).toMeasure.real H/(m*ζ)) =
    ENNReal.ofReal (1/(m*ζ)) * (g z).toMeasure H
  rw [div_eq_mul_inv,ENNReal.ofReal_mul measureReal_nonneg,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),one_div,mul_comm]

/-- Entire actual bad-label terminal WEIGHT, in the original real
normalization. The Brownian route bound has already summed the labels. -/
theorem gridCharge_exterior (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (hz : ReaderInitial ρ f) (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y : ℝ) {L ζ m : ℝ}
    (hl : 1 < L) (hζ : 0 < ζ) (hm : 0 < m) (hMass : (gap p).toMeasure.real univ = m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    {J : Finset ℕ} (hj : ∀ j ∈ J, j < 2^(N-2))
    (hb : ∀ j ∈ J, (N:ℝ)/8 < (Unified.AncestorWiener.outside (N-2) j:ℝ)) :
    (∑ j ∈ J, ∫ z, gridCharge p N t y L ζ m init kit (N-2) j z ∂ρ) ≤
      Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)/ζ := by
  let a := Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)
  have hc0 (j : ℕ) (hj' : j ∈ J) : 0 ≤ ∫ z, gridCharge p N t y L ζ m init kit (N-2) j z ∂ρ :=
    integral_nonneg_of_ae (gridCharge_nonneg hf p ho N t y L hζ hm init kit (N-2) j (hj j hj'))
  have hmass : (gap p).toMeasure univ = ENNReal.ofReal m := by
    rw [← hMass,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hCost := Finset.sum_le_sum (s:=J) fun j hj' => gridCharge_gap_cost hf hz p ho hn y L hζ hm init kit j (hj j hj')
  rw [← ENNReal.ofReal_sum_of_nonneg hc0,← Finset.mul_sum] at hCost
  have hroute := original_exterior_gap_budget hf hh p ho hn ht y hl init kit hj hb
  change (∑ j ∈ J, ∫⁻ z, ∫⁻ x, (Metric.ball y (r N)).indicator 1 x
      ∂(gridTerminalGap p N t y L init kit j z).toMeasure ∂ρ) ≤ ENNReal.ofReal a * (gap p).toMeasure univ at hroute
  have h := hCost.trans (mul_le_mul_of_nonneg_left hroute (by positivity : 0 ≤ ENNReal.ofReal (1/(m*ζ))))
  rw [hmass,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(m*ζ))] at h
  have e : 1/(m*ζ)*(a*m)=a/ζ := by field_simp
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ a/ζ)).mp h

#print axioms gridCharge_marginal
#print axioms gridCharge_gap_cost
#print axioms gridCharge_exterior
end Unified.Local16.Ancestor14
