import Unified.Local16.AncestorTree14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

def rowEdge (H : History) (n j : ℕ) : FM × FM := (H n j,H n (j+1))

theorem rowEdge_meas (n j : ℕ) : Measurable (fun H : History => rowEdge H n j) :=
  (((measurable_pi_apply j).comp (measurable_pi_apply n))).prodMk
    ((measurable_pi_apply (j+1)).comp (measurable_pi_apply n))

/-- Every adjacent edge of the actual recursive label tree is ordered,
at every finite grid level, on the same noise realization. -/
theorem historySeq_order (hf : RepresentsFamily sol ρ K f) (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n)) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    {H : Ω → History} (hH : Measurable H) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hi : IndepFun H N P) (h0 : ∀ᵐ w ∂P, (H w 0 0).toMeasure ≤ (H w 0 1).toMeasure)
    (n : ℕ) :
    ∀ᵐ w ∂P, ∀ j < 2^n,
      (historySeq B d kit H N n w n j).toMeasure ≤
        (historySeq B d kit H N n w n (j+1)).toMeasure := by
  induction n with
  | zero =>
    filter_upwards [h0] with w hw
    intro j hj
    have e : j=0 := by omega
    subst j
    exact hw
  | succ n ih =>
    let U := historySeq B d kit H N n
    let Z := noiseSeq d kit N n
    have hU := historySeq_meas hf.measurable B hB d kit hH hN n
    have hZ := noiseSeq_preserving d kit hN n
    have hUZ := historySeq_indep hf.measurable B hB d kit hH hN hi n
    have hs (j : ℕ) (hj : j < 2^n) :
        ∀ᵐ w ∂P, ∀ t : ℝ≥0,
          (readState f (U w n j) t (Z w)).toMeasure ≤
          (readState f (middle (B n) (rowEdge (U w) n j)) t (Z w)).toMeasure ∧
          (readState f (middle (B n) (rowEdge (U w) n j)) t (Z w)).toMeasure ≤
          (readState f (U w n (j+1)) t (Z w)).toMeasure := by
      have hm := rowEdge_meas n j
      have ho : ∀ᵐ w ∂P, (rowEdge (U w) n j).1.toMeasure ≤ (rowEdge (U w) n j).2.toMeasure :=
        ih.mono fun w hw => hw j hj
      exact split_reader_order hf (hm.comp hU) hZ (hUZ.comp hm measurable_id) ho (hB n)
    have hs' : ∀ᵐ w ∂P, ∀ j < 2^n, ∀ t : ℝ≥0,
          (readState f (U w n j) t (Z w)).toMeasure ≤
          (readState f (middle (B n) (rowEdge (U w) n j)) t (Z w)).toMeasure ∧
          (readState f (middle (B n) (rowEdge (U w) n j)) t (Z w)).toMeasure ≤
          (readState f (U w n (j+1)) t (Z w)).toMeasure := by
      apply ae_all_iff.mpr
      intro j
      by_cases hj : j < 2^n
      · exact (hs j hj).mono fun _ hw _ => hw
      · exact ae_of_all _ fun _ h => False.elim (hj h)
    filter_upwards [hs'] with w hw
    intro j hj
    let k := j/2
    have hk : k < 2^n := by
      dsimp [k]
      rw [pow_succ] at hj
      omega
    have ho := hw k hk (d n)
    by_cases hpar : j % 2 = 0
    · have ej : j = 2*k := by dsimp [k]; omega
      rw [ej,historySeq_even,historySeq_odd]
      exact ho.1
    · have ej : j = 2*k+1 := by dsimp [k]; omega
      rw [ej,historySeq_odd,show 2*k+1+1 = 2*(k+1) by omega,historySeq_even]
      exact ho.2

/-- Actual nonnegative observation of the common-reader random-start
gap equals Brownian heat of the original gap. No moment assumption,
and no assumption that gaps themselves solve the SPDE. -/
theorem random_gap_heat_lintegral (hf : RepresentsFamily sol ρ K f)
    (hh : ReaderHeat ρ f) {V : Ω → FM × FM} {N : Ω → E} (hV : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (ho : ∀ᵐ w ∂P, (V w).1.toMeasure ≤ (V w).2.toMeasure)
    (t : ℝ≥0) (ht : 0 < t) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ w, ∫⁻ x, q x ∂(gap (readPair f (V w) (N w) t)).toMeasure ∂P) =
    ∫⁻ w, ∫⁻ x, heatBorel (t:ℝ) q x ∂(gap (V w)).toMeasure ∂P := by
  let G : (FM × FM) × E → ℝ≥0∞ := fun z =>
    ∫⁻ x, q x ∂(gap (readPair f z.1 z.2 t)).toMeasure
  have hG : Measurable G :=
    (Measure.measurable_lintegral hq).comp
      (measurable_subtypeVal.comp (gap_meas.comp (readPair_meas hf.measurable t)))
  rw [show (∫⁻ w, ∫⁻ x, q x ∂(gap (readPair f (V w) (N w) t)).toMeasure ∂P) =
    ∫⁻ w, G (V w,N w) ∂P from rfl,history_lintegral hV hN hi G hG]
  apply lintegral_congr_ae
  filter_upwards [ho] with w hw
  have hm : Measurable (fun z => gap (readPair f (V w) z t)) :=
    gap_meas.comp ((readPair_meas hf.measurable t).comp measurable_prodMk_left)
  change (∫⁻ z, ∫⁻ x, q x ∂(gap (readPair f (V w) z t)).toMeasure ∂ρ) =
    ∫⁻ x, heatBorel (t:ℝ) q x ∂(gap (V w)).toMeasure
  rw [← mean_lintegral hm hq,reader_gap_heat hf hh (V w) hw t ht,diffuse_lintegral _ _ hq]
  rfl

/-- Exact summation of positive gaps, not an equality of endpoints
alone. This supplies the original sum of all parent inside increments. -/
theorem sum_gaps_add (u : Row) (n : ℕ)
    (ho : ∀ i < n, (u i).toMeasure ≤ (u (i+1)).toMeasure) :
    u 0 + (∑ i ∈ Finset.range n, gap (u i,u (i+1))) = u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,ih (fun i hi => ho i (by omega))]
    exact gap_add (u n,u (n+1)) (ho n (by omega))

#print axioms rowEdge_meas
#print axioms historySeq_order
#print axioms random_gap_heat_lintegral
#print axioms sum_gaps_add
end Unified.Local16.Ancestor14
