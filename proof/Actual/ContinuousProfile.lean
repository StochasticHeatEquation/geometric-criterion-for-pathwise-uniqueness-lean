import Actual.Modify
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- Fixed deterministic time. The definition makes no samplewise selection. -/
def continuousProfile (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (ht : 0 < T)
    (x : ℝ) (ω : Ω) : ℝ≥0 :=
  (HeatStart.evolve μ T x + version (noisePart μ X ht) x ω).toNNReal

theorem heat_cont (μ : FiniteMeasure ℝ) (ht : 0 < T) : Continuous (HeatStart.evolve μ T) :=
  continuous_iff_continuousAt.mpr fun x =>
    (HeatStart.joint_continuous μ ht x).comp (f:=fun y => ((T:ℝ),y))
      (continuous_const.prodMk continuous_id).continuousAt

omit [IsProbabilityMeasure P] in
theorem continuousProfile_meas (ha : Adapted F X) (ht : 0 < T) :
    Measurable[(borel ℝ).prod (F T)] (Function.uncurry (continuousProfile μ X ht)) := by
  have hh := profile_measurable ha ht
  let : MeasurableSpace Ω := F T
  have hm (x) : Measurable (noisePart μ X ht x) :=
    (NNReal.continuous_coe.measurable.comp
      (hh.comp (measurable_const.prodMk measurable_id))).sub measurable_const
  exact (((heat_cont μ ht).measurable.comp measurable_fst).add (version_meas hm)).real_toNNReal

structure SpatialVersion (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (ht : 0 < T) : Prop where
  measurable : Measurable[(borel ℝ).prod (F T)] (Function.uncurry (continuousProfile μ X ht))
  agrees : ∀ x, continuousProfile μ X ht x =ᵐ[P] profile X ht x
  fixed : ∀ᵐ ω ∂P, Continuous (fun x => continuousProfile μ X ht x ω) ∧
    (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => continuousProfile μ X ht x ω)

theorem version_of_modulus (ha : Adapted F X) (ht : 0 < T)
    (he : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω))
    {L : ℝ} (hL : 0 ≤ L) (hq : 0 < q) (hH : 1 < H*q)
    (h : modulus P (noisePart μ X ht) q H L) : SpatialVersion P F μ X ht := by
  obtain ⟨hc,hs⟩ := version_ae h hq hL hH
  have hm := continuousProfile_meas (μ:=μ) ha ht
  have hi : ∀ x, continuousProfile μ X ht x =ᵐ[P] profile X ht x := by
    intro x
    filter_upwards [hs x] with ω hw
    simp [continuousProfile,hw,noisePart]
  have hm' : Measurable (Function.uncurry (continuousProfile μ X ht)) :=
    hm.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hp : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hh : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, continuousProfile μ X ht x ω = profile X ht x ω :=
    (Measure.ae_ae_comm (p:=fun x ω => continuousProfile μ X ht x ω = profile X ht x ω)
      (measurableSet_eq_fun hm' hp)).mp (ae_of_all _ hi)
  refine ⟨hm,hi,?_⟩
  filter_upwards [hc,he,hh] with ω hw hd hu
  refine ⟨continuous_real_toNNReal.comp ((heat_cont μ ht).add hw),hd.trans (withDensity_congr_ae ?_)⟩
  filter_upwards [hu] with x hx
  rw [hx]

theorem stable_exponents (α : Stable.Index) :
    ∃ H q : ℝ, 0 < H ∧ H < min 1 ((3-α.val)/α.val) ∧ 1 ≤ q ∧ q < α.val ∧ 1 < H*q := by
  have ha := zero_lt_one.trans α.property.1
  have he : 1/α.val < min 1 ((3-α.val)/α.val) :=
    lt_min ((div_lt_one ha).mpr α.property.1) ((div_lt_div_iff_of_pos_right ha).mpr
      (by linarith [α.property.2]))
  obtain ⟨H,hl,hu⟩ := exists_between he
  have hH : 0 < H := lt_trans (by positivity) hl
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_iff₀ hH).mpr
    (by rw [mul_comm];exact (div_lt_iff₀ ha).mp hl : 1 < α.val * H))
  refine ⟨H,q,hH,hu,le_trans ((le_div_iff₀ hH).mpr ?_) hq.le,hq',?_⟩
  · simpa using (lt_min_iff.mp hu).1.le
  · rw [mul_comm]; exact (div_lt_iff₀ hH).mp hq

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

theorem gaussian_continuous (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) :
    SpatialVersion P F μ X ht := by
  obtain ⟨hn,hb⟩ := gaussian_spatial h ht (by norm_num : (2:ℝ) ≤ 4)
  exact version_of_modulus h.paths.adapted ht (gaussian_density h ht) hn
    (by norm_num : (0:ℝ) < 4) (by norm_num : (1:ℝ) < (1/2)*4) hb

theorem stable_continuous (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) :
    SpatialVersion P F μ X ht := by
  obtain ⟨H,q,hH,hH',hq,hq',hp⟩ := stable_exponents α
  obtain ⟨hn,hb⟩ := stable_spatial h ht hq hq' hH hH'
  exact version_of_modulus h.paths.adapted ht (stable_density h ht) hn
    (zero_lt_one.trans_le hq) hp hb

end SHEClosed.Actual.Regularity
