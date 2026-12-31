/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Gate.lean. -/
import Unified.Local17.PinActualOutput
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {a γ r k x j : ℝ} {n : ℕ}

def endCut (n : ℕ) : ℝ := 1 - 1/((n:ℝ)+1)

theorem endCut_lt (n : ℕ) : endCut n < 1 := sub_lt_self _ (by positivity)

def row (u : Paths.Field Ω) (r k : ℝ) (ω : Ω) := scaled r k (field u ω)

def gate (a j x r k : ℝ) (u : Paths.Field Ω) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ q : ℚ, ⨅ _ : 0 < (q:ℝ) ∧ ¬ eligible a j x (row u r k ω) n q,
    ((r*(q:ℝ)).toNNReal : WithTop ℝ≥0)

omit m in
theorem gate_ge (hr : 0 < r) {ω : Ω} {q : ℚ}
    (he : eligible a j x (row u r k ω) n q) :
    ((r*(q:ℝ)).toNNReal : WithTop ℝ≥0) ≤ gate a j x r k u n ω := by
  refine le_iInf fun s => le_iInf fun h => WithTop.coe_le_coe.mpr (Real.toNNReal_mono
    (mul_le_mul_of_nonneg_left ?_ hr.le))
  by_contra! hh
  apply h.2
  exact ⟨hh.le.trans he.1,lt_of_le_of_lt (lintegral_mono_set (show before s ⊆ before q from
    fun _ h => lt_trans h hh)) he.2⟩

omit m in
theorem mem_active (hr : 0 < r) {ω : Ω} {z : ℝ × ℝ} (hz : 0 < z.1)
    (h : ((r*z.1).toNNReal : WithTop ℝ≥0) < gate a j x r k u n ω) :
    z ∈ active a j x (row u r k ω) n := by
  obtain ⟨t,h1,h2⟩ := exists_between h
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h2)
  have hl := WithTop.coe_lt_coe.mp h1
  have he : r*z.1 < s := (Real.le_coe_toNNReal _).trans_lt hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((lt_div_iff₀' hr).mpr he)
  refine mem_iUnion.mpr ⟨q,hq,?_⟩
  by_contra hh
  have hu : gate a j x r k u n ω ≤ ((r*q).toNNReal : WithTop ℝ≥0) :=
    iInf₂_le q (show 0 < (q:ℝ) ∧ ¬ eligible a j x (row u r k ω) n q from ⟨hz.trans hq,hh⟩)
  exact h2.not_ge (hu.trans (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr
    ((lt_div_iff₀' hr).mp hq').le)))

theorem gate_observed (hu : Paths.PredictableField F.predictable u)
    (hr : 0 < r) (q : ℚ) (t : ℝ≥0) (ht : (r*q).toNNReal ≤ t) :
    MeasurableSet[F t] {ω | eligible a j x (row u r k ω) n q} := by
  let : MeasurableSpace Ω := F t
  let c := fun s : ℝ => (⟨min (r*s).toNNReal t,min_le_right _ t⟩ : Iic t)
  have hc : Measurable c :=
    (((measurable_const (a:=r)).mul measurable_id).real_toNNReal.min measurable_const).subtype_mk
  let U := fun ω (z : ℝ × ℝ) => u (c z.1).val ω (Real.sqrt r*z.2) / (r^k).toNNReal
  have hp : Measurable[_,F.predictable] (fun p : Ω × ℝ × ℝ => ((c p.2.1).val,p.1)) :=
    (measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hc.comp measurable_snd.fst).prodMk measurable_fst)
  have hm : Measurable (Function.uncurry U) :=
    (hu.comp (hp.prodMk (measurable_const.mul measurable_snd.snd))).div_const _
  have he (ω : Ω) : clock a j x (row u r k ω) (before q) = clock a j x (U ω) (before q) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=unitBox) (show MeasurableSet (before q) from
      measurableSet_lt measurable_fst measurable_const)] with z hz
    have hh := (Real.toNNReal_mono (mul_le_mul_of_nonneg_left (show z.1 ≤ (q:ℝ) from
      le_of_lt hz) hr.le)).trans ht
    simp only [row,scaled,dilate,Prod.map,field,c,U,cost,min_eq_left hh]
  simp only [eligible,he]
  exact (MeasurableSet.const _).inter (measurableSet_lt
    ((measurable_cost _ _ _ hm).lintegral_prod_right' (ν:=unitBox.restrict (before q))) measurable_const)

theorem gate_stop [F.IsRightContinuous] (hu : Paths.PredictableField F.predictable u)
    (hr : 0 < r) : IsStoppingTime F (gate a j x r k u n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have he : {ω | gate a j x r k u n ω < t} =
      ⋃ q : ℚ, ⋃ (_ : (r*q).toNNReal < t),
        {ω | 0 < (q:ℝ) ∧ ¬ eligible a j x (row u r k ω) n q} := by
    ext ω
    simp only [gate,iInf_lt_iff,mem_ofPred_eq,mem_iUnion,WithTop.coe_lt_coe]
    exact exists_congr fun q => ⟨fun ⟨h1,h2⟩ => ⟨h2,h1⟩, fun ⟨h1,h2⟩ => ⟨h2,h1⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    (MeasurableSet.const _).inter (gate_observed hu hr q t hq.le).compl

omit m in
theorem gate_ae (hr : 0 < r) (ω : Ω) :
    ∀ᵐ z ∂unitBox, ((r*z.1).toNNReal : WithTop ℝ≥0) ≤ gate a j x r k u n ω →
      z ∈ active a j x (row u r k ω) n := by
  have h (v : WithTop ℝ≥0) : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      ((r*s).toNNReal : WithTop ℝ≥0) ≠ v := by
    induction v using WithTop.recTopCoe with
    | top => exact ae_of_all _ fun _ => WithTop.coe_ne_top
    | coe v =>
      have hn : ∀ᵐ s : ℝ, s ≠ (v:ℝ)/r := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Ioo] with s hs hs'
      intro he
      have e := congrArg NNReal.toReal (WithTop.coe_eq_coe.mp he)
      rw [Real.coe_toNNReal _ (mul_pos hr hs'.1).le] at e
      exact hs ((eq_div_iff hr.ne').mpr ((mul_comm _ _).trans e))
  have hp : ∀ᵐ z ∂unitBox, z.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hp,Measure.quasiMeasurePreserving_fst.ae (h (gate a j x r k u n ω))] with z hz hne
  exact fun hle => mem_active hr hz.1 (lt_of_le_of_ne hle hne)
end G17Closed.Actual
