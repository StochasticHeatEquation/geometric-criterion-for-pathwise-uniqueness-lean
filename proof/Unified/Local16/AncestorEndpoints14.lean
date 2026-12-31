import Unified.Local16.AncestorInitial14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def cutTime (s : ℝ≥0) (d : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 := s + ∑ i ∈ Finset.range n, d i

theorem cutTime_succ (s : ℝ≥0) (d : ℕ → ℝ≥0) (n : ℕ) :
    cutTime s d (n+1) = cutTime s d n + d n := by
  simp [cutTime,Finset.sum_range_succ,add_assoc]

theorem random_reader_initial (hf : Measurable f) (hzero : ReaderInitial ρ f)
    {V : Ω → FM} {N : Ω → E} (hV : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P) :
    ∀ᵐ w ∂P, readState f (V w) 0 (N w) = V w := by
  have hm : Measurable (fun z : FM × E => (f z).val 0) :=
    ((measurable_pi_apply 0).comp measurable_subtypeVal).comp hf
  have hs : MeasurableSet {z : FM × E | (f z).val 0 = z.1} :=
    measurableSet_eq_fun hm measurable_fst
  have hprod : ∀ᵐ z ∂(P.map V).prod ρ, (f z).val 0 = z.1 := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    exact ae_of_all _ hzero
  have hmap := hi.map_prod_eq_prod_map_map hV.aemeasurable hN.measurable.aemeasurable
  rw [hN.map_eq] at hmap
  rw [← hmap] at hprod
  exact (ae_map_iff (hV.prodMk hN.measurable).aemeasurable hs).mp hprod

/-- Lower endpoint is precisely the original state at every future time
after its cut, with no change of driving array. -/
theorem init_lower_future (hf : Measurable f)
    (p : FM × FM) (s : ℝ≥0) (init : ShiftKit ρ f s)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n)) (n : ℕ) :
    ∀ᵐ z ∂ρ, ∀ t : ℝ≥0,
    readState f (historySeq B d kit (initHistory f p s) init.g n z n 0) t
      (noiseSeq d kit init.g n z) = readState f p.1 (cutTime s d n+t) z := by
  induction n with
  | zero =>
    filter_upwards [init.restart p.1] with z hz
    intro t
    have h := congrArg (fun x : Cad => x.val t) hz
    simpa [historySeq,initHistory,setRow,initRow,noiseSeq,cutTime,readState,tail] using h.symm
  | succ n ih =>
    filter_upwards [ih,history_restart_node hf B hB d kit (initHistory_meas hf p s)
        init.preserving (initHistory_indep p s init) n 0] with z hz hrest
    intro t
    have h := (hrest t).symm.trans (hz (d n+t))
    simpa only [mul_zero,cutTime_succ,add_assoc] using h

/-- Upper endpoint is precisely the original upper path, at the actual
last node of each finite dyadic row. -/
theorem init_upper_future (hf : Measurable f)
    (p : FM × FM) (s : ℝ≥0) (init : ShiftKit ρ f s)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n)) (n : ℕ) :
    ∀ᵐ z ∂ρ, ∀ t : ℝ≥0,
    readState f (historySeq B d kit (initHistory f p s) init.g n z n (2^n)) t
      (noiseSeq d kit init.g n z) = readState f p.2 (cutTime s d n+t) z := by
  induction n with
  | zero =>
    filter_upwards [init.restart p.2] with z hz
    intro t
    have h := congrArg (fun x : Cad => x.val t) hz
    simpa [historySeq,initHistory,setRow,initRow,noiseSeq,cutTime,readState,tail] using h.symm
  | succ n ih =>
    filter_upwards [ih,history_restart_node hf B hB d kit (initHistory_meas hf p s)
        init.preserving (initHistory_indep p s init) n (2^n)] with z hz hrest
    intro t
    have h := (hrest t).symm.trans (hz (d n+t))
    simpa only [pow_succ',cutTime_succ,add_assoc] using h

theorem init_endpoints (hf : Measurable f) (hzero : ReaderInitial ρ f)
    (p : FM × FM) (s : ℝ≥0) (init : ShiftKit ρ f s)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n)) (n : ℕ) :
    ∀ᵐ z ∂ρ, historySeq B d kit (initHistory f p s) init.g n z n 0 =
      readState f p.1 (cutTime s d n) z ∧
      historySeq B d kit (initHistory f p s) init.g n z n (2^n) =
      readState f p.2 (cutTime s d n) z := by
  let U := historySeq B d kit (initHistory f p s) init.g n
  let Z := noiseSeq d kit init.g n
  have hU := historySeq_meas hf B hB d kit (initHistory_meas hf p s) init.preserving n
  have hZ := noiseSeq_preserving d kit init.preserving n
  have hUZ := historySeq_indep hf B hB d kit (initHistory_meas hf p s) init.preserving
    (initHistory_indep p s init) n
  have hv (j : ℕ) : Measurable (fun H : History => H n j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply n)
  have h0 (j : ℕ) : ∀ᵐ z ∂ρ, readState f (U z n j) 0 (Z z) = U z n j :=
    random_reader_initial hf hzero ((hv j).comp hU) hZ (hUZ.comp (hv j) measurable_id)
  filter_upwards [h0 0,h0 (2^n),init_lower_future hf p s init B hB d kit n,
    init_upper_future hf p s init B hB d kit n] with z h1 h2 hlo hup
  exact ⟨h1.symm.trans (by simpa using hlo 0),h2.symm.trans (by simpa using hup 0)⟩

theorem routeTest_le_one (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (n j : ℕ)
    {q : ℝ → ℝ≥0∞} (hq : ∀ x, q x ≤ 1) :
    ∀ x, routeTest B d n j q x ≤ 1 := by
  induction n generalizing j q with
  | zero => exact hq
  | succ n ih =>
    apply ih (j/2)
    intro x
    by_cases hx : x ∈ childRegion (B n) (j%2 != 0)
    · rw [indicator_of_mem hx]
      unfold heatBorel
      exact (lintegral_mono fun z => hq _).trans_eq (by simp)
    · rw [indicator_of_notMem hx]
      exact zero_le

/-- Each true tree edge's mass has finite ordinary first moment, with no
new integrability premise: dominated route tests, finite original gap. -/
theorem initHistory_mass_int (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    (s : ℝ≥0) (hs : 0 < s) (init : ShiftKit ρ f s)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (hd : ∀ n, 0 < d n) (kit : ∀ n, ShiftKit ρ f (d n))
    (n j : ℕ) (hj : j < 2^n) :
    Integrable (fun z => (gap (rowEdge
      (historySeq B d kit (initHistory f p s) init.g n z) n j)).toMeasure.real univ) ρ := by
  let V : E → FM := fun z => gap (rowEdge
      (historySeq B d kit (initHistory f p s) init.g n z) n j)
  have hv : Measurable V := gap_meas.comp ((rowEdge_meas n j).comp
    (historySeq_meas hf.measurable B hB d kit (initHistory_meas hf.measurable p s) init.preserving n))
  refine ⟨((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtypeVal.comp hv)).ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := initHistory_route_mean hf hh p ho s hs init B hB d hd kit n j hj
    (q:=fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul] at h
  change (∫⁻ z, (V z).toMeasure univ ∂ρ) < ∞
  rw [show (∫⁻ z, (V z).toMeasure univ ∂ρ) =
    ∫⁻ z, routeTest B d n j (fun _ => 1) z ∂diffuse (s:ℝ) (gap p).toMeasure from h]
  refine lt_of_le_of_lt (lintegral_mono (routeTest_le_one B d n j fun _ => le_rfl)) ?_
  simp [measure_ne_top]

#print axioms random_reader_initial
#print axioms init_lower_future
#print axioms init_upper_future
#print axioms init_endpoints
#print axioms routeTest_le_one
#print axioms initHistory_mass_int
end Unified.Local16.Ancestor14
