import Unified.Local16.UniformClockRootAux
import Unified.ClockOne
import Unified.ConvKernel
import SheTheorem.StoppedField

/- Closed first hit of the amplitude clock.  The Ioc input convention is
   retained, even for the jump at the stopping time. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv
namespace Unified.Local16.ClockRoot
open RootAux
variable {Ω : Type*} {T t : ℝ≥0} {a γ : ℝ} {u v : Paths.Field Ω} {m : ℝ≥0∞}

def strip (t : ℝ≥0) := Ioo (0:ℝ) (t:ℝ) ×ˢ (univ : Set ℝ)

theorem strip_eq (t : ℝ≥0) :
    Clock.spaceTime t = (volume : Measure (ℝ × ℝ)).restrict (strip t) := by
  rw [strip,Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,Measure.restrict_univ]

theorem restrict_lt (ht : t ≤ T) :
    (Clock.spaceTime T).restrict {z : ℝ × ℝ | z.1 < (t:ℝ)} = Clock.spaceTime t := by
  rw [strip_eq,strip_eq,Measure.restrict_restrict (measurableSet_lt measurable_fst measurable_const)]
  congr 1
  ext p
  exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,trivial⟩,
    fun h => ⟨h.1.2,⟨⟨h.1.1,h.1.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩,trivial⟩⟩⟩

def read (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) : ℝ≥0∞ := u p.1.toNNReal ω p.2
def accrued (a : ℝ) (v : Paths.Field Ω) (ω : Ω) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, Clock.power v a ω p ∂Clock.spaceTime t
def hit (T : ℝ≥0) (a : ℝ) (v : Paths.Field Ω) (m : ℝ≥0∞) (ω : Ω) :=
  first T (accrued a v ω) m
def B (T : ℝ≥0) (a : ℝ) (v : Paths.Field Ω) (m : ℝ≥0∞) (ω : Ω) :=
  accrued a v ω (hit T a v m ω)
def fullNorm (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) :=
  (accrued 2 u ω T) ^ (1/2:ℝ)
def mass (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) := ∫⁻ p, read u ω p ∂Clock.spaceTime T
def MassBudget [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0) (μ : FiniteMeasure ℝ)
    (u : Paths.Field Ω) := (∫⁻ ω, mass T u ω ∂P) ≤ (T:ℝ≥0∞) * μ.toMeasure univ

theorem accrued_mono (a : ℝ) (v : Paths.Field Ω) (ω : Ω) : Monotone (accrued a v ω) := by
  intro t T ht
  unfold accrued
  rw [← restrict_lt ht]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem hit_le (ω : Ω) : hit T a v m ω ≤ T := first_le

theorem before {ω : Ω} (ht : t < hit T a v m ω) : accrued a v ω t < m :=
  first_before ht

theorem cap_B (ω : Ω) : B T a v m ω ≤ m := by
  apply first_cap ((volume : Measure (ℝ × ℝ)).restrict {z | 0 < z.1}) (Clock.power v a ω)
  · intro t
    rw [accrued,strip_eq,Measure.restrict_restrict (measurableSet_lt measurable_fst measurable_const)]
    congr 2
    ext p
    simp [strip,and_comm]
  · simp [accrued,Clock.spaceTime]

theorem B_prefix (ω : Ω) :
    B T a v m ω =
      ∫⁻ p in {z : ℝ × ℝ | z.1 < (hit T a v m ω : ℝ)}, read v ω p ^ a ∂Clock.spaceTime T := by
  rw [restrict_lt (hit_le ω)]
  rfl

variable [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}

theorem read_meas (hu : Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (read u)) := by
  have h := Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact (h.comp (((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
    measurable_fst).prodMk measurable_snd.snd)).coe_nnreal_ennreal

theorem accrued_past (hv : Paths.PredictableField F.predictable v) (a : ℝ) (t : ℝ≥0) :
    Measurable[F t] (fun ω => accrued a v ω t) := by
  have rep (ω : Ω) : accrued a v ω t =
      ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y, (v (min s.toNNReal t) ω y : ℝ≥0∞) ^ a := by
    rw [accrued,Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hv a ω).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rfl
  simp_rw [rep]
  let : MeasurableSpace Ω := F t
  let c (s : ℝ) : Iic t := ⟨min s.toNNReal t, min_le_right s.toNNReal t⟩
  have hc : Measurable c := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hp : @Measurable ((Ω × ℝ) × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.1.2).val,p.1.1)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_fst.snd).prodMk measurable_fst.fst)
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => (v (c p.1.2) p.1.1 p.2 : ℝ≥0∞) ^ a) :=
    (Measurable.comp hv (hp.prodMk measurable_snd)).coe_nnreal_ennreal.pow_const _
  exact (hm.lintegral_prod_right' (ν := volume)).lintegral_prod_right'

theorem hit_stop [F.IsRightContinuous] (hv : Paths.PredictableField F.predictable v) :
    IsStoppingTime F (fun ω => (hit T a v m ω : WithTop ℝ≥0)) :=
  first_stop (accrued_mono a v) (accrued_past hv a)

theorem hit_meas (hv : Paths.PredictableField F.predictable v) : Measurable (hit T a v m) := by
  apply measurable_of_Iio
  intro t
  exact first_meas (accrued_mono a v) t (fun s _ => (accrued_past hv a s).mono (F.le s) le_rfl)

theorem B_meas (hv : Paths.PredictableField F.predictable v) : Measurable (B T a v m) := by
  let S := {p : Ω × ℝ × ℝ | p.2.1 < (hit T a v m p.1 : ℝ)}
  have hs : MeasurableSet S := measurableSet_lt measurable_snd.fst
    (NNReal.continuous_coe.measurable.comp ((hit_meas hv).comp measurable_fst))
  have he : B T a v m = fun ω =>
      ∫⁻ z, S.indicator (fun p => read v p.1 p.2 ^ a) (ω,z) ∂Clock.spaceTime T := by
    funext ω
    rw [B_prefix, ← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
    rfl
  rw [he]
  unfold Clock.spaceTime
  exact (((read_meas hv).pow_const a).indicator hs).lintegral_prod_right'

theorem mass_meas (hu : Paths.PredictableField F.predictable u) : Measurable (mass T u) := by
  unfold mass Clock.spaceTime
  exact (read_meas hu).lintegral_prod_right

omit mΩ in
theorem field_norm_bound {ω : Ω} {U : Conv.Space}
    (he : ∀ᵐ p ∂Clock.spaceTime t, U p = (u p.1.toNNReal ω p.2 : ℝ)) :
    fullNorm t u ω ≤ ‖U‖ₑ := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.memLp U).aestronglyMeasurable, ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans ?_ (lintegral_mono' (show Clock.spaceTime t ≤ volume by
    rw [strip_eq]; exact Measure.restrict_le_self) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [he] with p hp
  simp only [Clock.power, hp, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, le_refl]

end Unified.Local16.ClockRoot
