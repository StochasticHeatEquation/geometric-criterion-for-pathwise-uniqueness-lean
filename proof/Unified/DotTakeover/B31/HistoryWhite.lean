import Unified.DotTakeover.B31.HistoryFactors
import Actual.RawMeas

/-! The raw grid law is computed directly from the given white noise.
It is not obtained by running the existence approximation a second time. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (W : WhiteNoise P F) {v : Paths.Field Ω} {L : Ω → B}

def whitePair (W : WhiteNoise P F) (v : Paths.Field Ω) (ω : Ω) : State :=
  (path v ω,Limit.white W ω)

theorem draw_white (ω : Ω) (p : Block) : draw (Limit.white W ω) p = W.value (band p) ω := by
  rcases p with ⟨⟨i,c⟩,hc⟩
  change (Real.sqrt 2)⁻¹ * (Limit.white W ω (address i c)) = _
  rw [Limit.white,coordinate_at _ ω hc,band_rect hc,inv_mul_cancel_left₀ (by positivity)]

theorem grid_white : GridLaw P (Limit.white W) := by
  intro I hI p w
  let e := Fintype.equivFin I
  let A := fun i => band (p i)
  obtain ⟨a,ha,hl⟩ := W.gaussian _ (A ∘ e.symm) (w ∘ e.symm)
  have hv : a = sq (∑ i, w i • ind (A i)) := by
    apply NNReal.eq
    rw [ha,← ind_cov (A ∘ e.symm) (w ∘ e.symm)]
    change ‖∑ i, w (e.symm i) • ind (A (e.symm i))‖^2 = ‖∑ i, w i • ind (A i)‖^2
    rw [e.symm.sum_comp (fun i => w i • ind (A i))]
  have he : (fun ω => ∑ i, w i * draw (Limit.white W ω) (p i)) =
      fun ω => ∑ j, (w ∘ e.symm) j * W.value ((A ∘ e.symm) j) ω := by
    funext ω
    simp only [draw_white]
    exact (e.symm.sum_comp (fun i => w i * W.value (A i) ω)).symm
  rw [hv] at hl
  rw [he]
  exact hl

theorem grid_congr {U : Type*} [MeasurableSpace U] {Q : Measure U} {R : U → ArrayR}
    (hm : Measurable R) (he : Q.map R = P.map (Limit.white W)) : GridLaw Q R := by
  intro I hI p w
  let g : ArrayR → ℝ := fun A => ∑ i, w i * draw A (p i)
  have hg : Measurable g := by unfold g draw readBlock; fun_prop
  change Q.map (g ∘ R) = _
  rw [← Measure.map_map hg hm,he,Measure.map_map hg (white_meas W)]
  exact grid_white W p w

theorem white_past (i : ℕ) (c : Node) (hc : 2 ≤ c.1) :
    Measurable[F (stop i c)] (fun ω => Limit.white W ω (address i c)) := by
  simp only [Limit.white,coordinate_at _ _ hc]
  exact measurable_const.mul (W.past _ _ (fun _ hx => hx.1.2))

theorem white_cell (i : ℕ) (c : Node) {t : ℝ≥0} (h : t ≤ start i c) :
    Measurable[futureNoise W.value t] (W.value ((cell i c).rectangle (start i c) (stop i c))) :=
  Measurable.of_comap_le (le_iSup_of_le
    ⟨(cell i c).rectangle (start i c) (stop i c),
      fun _ hx => (NNReal.coe_le_coe.mpr h).trans_lt hx.1.1⟩ le_rfl)

theorem white_after (v : Paths.Field Ω) (t : ℝ≥0) :
    Indep (F t) (later (whitePair W v) t) P := by
  have hf : Measurable[futureNoise W.value t] (afterCut t ∘ whitePair W v) := by
    apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (futureNoise W.value t) _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ t ≤ start i c
    · simp only [Function.comp,afterCut,whitePair,laterRaw,ite_eq_left h,Limit.white,
        coordinate_at _ _ h.1]
      exact measurable_const.mul (white_cell W i c h.2)
    simp only [Function.comp,afterCut,laterRaw,ite_eq_right h]
    exact measurable_const
  exact indep_of_indep_of_le (W.future t) le_rfl hf.comap_le

theorem white_all : Indep (F 0)
    (MeasurableSpace.comap (Limit.white W) inferInstance) P := by
  have hf : Measurable[futureNoise W.value 0] (Limit.white W) := by
    exact coordinates_meas (m:=futureNoise W.value 0) fun i c _ =>
      measurable_const.mul (white_cell (m:=m) (P:=P) (F:=F) W i c (t:=0) bot_le)
  exact indep_of_indep_of_le (W.future 0) le_rfl hf.comap_le

def density (ν : ProbabilityMeasure State) := display (Prod.fst ∘ sampleState ν)

def WhiteRealization (ν : ProbabilityMeasure State) :=
  RawRealization (sampleLaw ν) (filtration ν) (sampleState ν) ∧
  ∃ V : WhiteNoise (sampleLaw ν) (filtration ν),
    Limit.white V =ᵐ[sampleLaw ν] (Prod.snd ∘ sampleState ν) ∧
    (sampleLaw ν).map (whitePair V (density ν)) = (ν : Measure State)

theorem white_sample {ν : ProbabilityMeasure State}
    (hr : RawRealization (sampleLaw ν) (filtration ν) (sampleState ν))
    (h : (ν : Measure State).map Prod.snd = P.map (Limit.white W)) :
    WhiteRealization ν := by
  have hz := sample_meas ν
  have hm : (sampleLaw ν).map (Prod.snd ∘ sampleState ν) = P.map (Limit.white W) := by
    rw [← Measure.map_map measurable_snd hz,sample_map,h]
  have hg : GridLaw (sampleLaw ν) (Prod.snd ∘ sampleState ν) := by
    intro I hI p w
    exact grid_congr (P:=P) (F:=F) W (Q:=sampleLaw ν)
      (R:=Prod.snd ∘ sampleState ν) hz.snd hm p w
  have hc : ∀ᵐ ω ∂sampleLaw ν, canonicalRaw (sampleState ν ω).2 = (sampleState ν ω).2 := by
    have hs : MeasurableSet {a : ArrayR | canonicalRaw a = a} :=
      measurableSet_eq_fun canonical_cont.measurable measurable_id
    have hraw : Measurable (Prod.snd ∘ sampleState ν) := hz.snd
    apply (ae_map_iff (μ:=sampleLaw ν) hraw.aemeasurable hs).mp
    rw [hm]
    exact (ae_map_iff (white_meas W).aemeasurable hs).mpr
      (ae_of_all _ fun ω => canonical_fixed ω)
  let V := realize_white hz hg hr
  have hw : Limit.white V =ᵐ[sampleLaw ν] Prod.snd ∘ sampleState ν :=
    (white_array hz hg hr).symm.trans hc
  refine ⟨hr,V,hw,(Measure.map_congr ?_).trans (sample_map ν)⟩
  filter_upwards [hw] with ω hω
  exact Prod.ext (congrFun hr.exactPath ω) hω

variable [Nonempty State] [F.IsComplete P]

theorem conditional_white (hL : Measurable[F 0] L)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    ∀ᵐ b ∂P.map L, WhiteRealization (fibreLaw (whitePair W v) L P b) := by
  have hz : Measurable (whitePair W v) := white_pair_meas W hv hl
  have hp : ∀ t, now (whitePair W v) t ≤ F t :=
    past hv (limit_rep hv hl) (white_past W)
  have hr := conditional_realization hL hz hp (white_after W v)
  have hm := marginal (F:=F) hL hz measurable_snd (white_all W)
  filter_upwards [hr,hm] with b h h'
  exact white_sample W h h'

end SHEUnified.Group11.Fibre
