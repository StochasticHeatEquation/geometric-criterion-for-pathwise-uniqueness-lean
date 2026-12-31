import DS5R16First

/-! The law of an inserted point with no earlier competitor is exactly
    the raw law restricted to nonempty records, including all outside data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


def stream (W : Window a) := (intensity a).restrict W.carrier
def incoming (W : Window a) :=
  ((stream W).prod (law a)).restrict (free W)

theorem insertion (W : Window a) :
    (incoming W).map addPoint = (law a).restrict (events W) := by
  let D := rawDriver a
  ext B mb
  let E : Set (Point × Input) := Prod.snd ⁻¹' B ∩ free W
  have me : MeasurableSet E := (measurable_snd mb).inter (free_meas W)
  have eq : addPoint ⁻¹' B ∩ free W = (fun z => (z.1,edited D z)) ⁻¹' E := by
    ext z
    change (addPoint z ∈ B ∧ z ∈ free W) ↔
      (addPoint z ∈ B ∧ (z.1,addPoint z) ∈ free W)
    rw [before_add]
  rw [Measure.map_apply addPoint_meas mb,incoming,Measure.restrict_apply (addPoint_meas mb),
    stream,eq,← Measure.map_apply (measurable_fst.prodMk (edited_meas D)) me,
    joint_insertion,Measure.bind_apply me (tagged_meas D W).aemeasurable,
    Measure.restrict_apply mb,← lintegral_indicator_one (mb.inter (events_meas W))]
  apply lintegral_congr_ae
  filter_upwards [samples D W,window_finite D W] with ν good fi
  rw [tagged,ite_eq_left fi,Measure.map_apply measurable_prodMk_right me]
  change ν.restrict W.carrier {p | ν ∈ B ∧ (p,ν) ∈ free W} =
    (B ∩ events W).indicator (fun _ => (1:ℝ≥0∞)) ν
  change Good ν W.carrier at good
  by_cases hb : ν ∈ B
  · simpa [Set.indicator,hb] using earliest_atom W good
  simp [Set.indicator,hb]

theorem record_ae (W : Window a) {G : Input → Prop}
    (h : ∀ᵐ ν ∂law a, G ν) : ∀ᵐ z ∂incoming W, G (addPoint z) := by
  apply ae_of_ae_map addPoint_meas.aemeasurable
  rw [insertion]
  exact ae_restrict_of_ae h

theorem actual_first (W : Window a) :
    ∀ᵐ z ∂incoming W,
      selector (addPoint z) W.carrier = z.1 ∧
      ∀ p, replace (addPoint z) z.1 p = z.2 + Measure.dirac p := by
  have hw : ∀ᵐ z ∂incoming W, z.1 ∈ W.carrier := by
    apply ae_restrict_of_ae
    exact (measurePreserving_fst (μ:=stream W) (ν:=law a)).quasiMeasurePreserving.ae
      (ae_restrict_mem W.measurable)
  filter_upwards [hw,ae_restrict_mem (free_meas W),
    record_ae W (G:=fun ν => Good ν W.carrier) (samples (rawDriver a) W)] with z hz he hg
  have hit : addPoint z {z.1} ≠ 0 := by
    simp [addPoint,Measure.add_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  have HF := (free_iff hg (p:=z.1) ⟨hz,hit⟩).mp ((before_add W z).mpr he)
  have pos : addPoint z W.carrier ≠ 0 :=
    fun h => hit (measure_mono_null (singleton_subset_iff.mpr hz) h)
  refine ⟨unique hg HF (selected hg pos),?_⟩
  intro p
  have eq := replace_id (atom hg hit).1 p
  unfold addPoint at eq
  rw [add_right_comm z.2] at eq
  ext B mb
  have h := congrArg (fun ν : Input => ν B) eq
  simp only [Measure.add_apply] at h
  exact (ENNReal.add_left_inj (measure_ne_top (Measure.dirac z.1) B)).mp h

#print axioms insertion
#print axioms actual_first
end DS5.Push
