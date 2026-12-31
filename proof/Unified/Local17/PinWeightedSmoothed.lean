/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Smoothed.lean. -/
import Unified.Local17.PinWeightedRoot
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild G17Closed.Joint G17Closed.Conditional
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : FiniteMeasure ℝ} {U : Ω → Slice} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {a γ p q : ℝ} {B K : ℝ≥0∞}
    {T : ℝ≥0} {J : Test → Ω → ℝ}

def field (u : Paths.Field Ω) (ω : Ω) : Slice := fun z => u z.1.toNNReal ω z.2

theorem field_measurable (F : Filtration ℝ≥0 m) (hu : Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (field u)) :=
  (predictable_measurable F hu).comp
    (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)

theorem scaled_measurable (r k : ℝ) (hu : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (fun ω => scaled r k (U ω))) :=
  (hu.comp (measurable_fst.prodMk ((measurable_dilate r).comp measurable_snd))).div_const _

def scaleClock (a γ r x : ℝ) (u : Slice) :=
  clock a (a*γ) (x/Real.sqrt r) (scaled r (scaling a γ) u) univ

def LMass (P : Measure Ω) (U : Ω → Slice) (j : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P, (∫⁻ z, (U ω z : ℝ≥0∞)^j ∂boxMeasure r) ≠ ⊤

/-- Uniform estimates for stopped convolutions are taken on the actual
rescaled slices and start. No equality of noise laws is postulated. -/
def ScaledMild (P : Measure Ω) (U : Ω → Slice) (μ : FiniteMeasure ℝ) (a γ p : ℝ) (K : ℝ≥0∞) :=
  ∀ r : ℝ, 0 < r → ∀ y, LocalMild P (fun ω => scaled r (scaling a γ) (U ω))
    (Weighted.start μ r (scaling a γ)) a (a*γ) p y K

theorem scaled_moment (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hk : K ≠ ⊤) (hu : Measurable (Function.uncurry U))
    (hi : LMass P U (a*γ)) (mild : ScaledMild P U μ a γ p K)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ ω, scaleClock a γ r x (U ω)^p ∂P) ≤ boundC a (a*γ) p K *
      (1 + ENNReal.ofReal (HeatStart.evolve μ r x / r^scaling a γ)^(a*γ*p)) := by
  have ha0 := zero_lt_one.trans ha
  have hj := (div_le_iff₀' ha0).mp hg
  have hj' : a*γ < a := by simpa using mul_lt_mul_of_pos_left hg' ha0
  rw [← scale_mean μ hr (scaling a γ) x]
  apply weighted_clock ha' (zero_lt_one.trans_le hj) hj' hp (one_le_mul_of_one_le_of_one_le hj hp)
    hk (scaled_measurable _ _ hu) _ (mild r hr _)
  filter_upwards [hi r hr] with ω hw
  exact scaled_finite hr (zero_lt_one.trans_le hj) _
    (hu.comp ((measurable_const (a:=ω)).prodMk measurable_id)) hw

def heatInput (U : Ω → Slice) (γ r x s : ℝ) (ω : Ω) (y : ℝ) :=
  heatKernel (r-s) (x-y) * (U ω (s,y) : ℝ)^γ

theorem heat_energy (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1)
    {r : ℝ} (hr : (T:ℝ) < r) (x : ℝ) (hu : Measurable (Function.uncurry U)) (ω : Ω) :
    energy a 0 T (heatInput U γ r x) ω ≤
      ENNReal.ofReal (r^scaling a γ)^a * scaleClock a γ r x (U ω) := by
  have ha0 := zero_lt_one.trans ha
  have hu' : Measurable (U ω) := hu.comp ((measurable_const (a:=ω)).prodMk measurable_id)
  unfold scaleClock
  rw [← scale_clock ha hg hg' (T.val_nonneg.trans_lt hr) x hu']
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel (r-p.1) (x-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
      ?_ measurable_const
    fun_prop
  have hf : Measurable (raw a (a*γ) r x (U ω)) :=
    (hm.ennreal_ofReal.pow_const a).mul (hu'.coe_nnreal_ennreal.pow_const _)
  unfold boxMeasure
  rw [lintegral_prod _ hf.aemeasurable]
  unfold energy
  apply le_trans _ (lintegral_mono_set (Ioc_subset_Ioc_right hr.le))
  apply le_of_eq
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  unfold heatInput raw
  rw [Real.eNorm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (by positivity)),
    ENNReal.ofReal_mul (heatKernel_nonneg _ _),ENNReal.mul_rpow_of_nonneg _ _ ha0.le,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg.le, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.rpow_mul,mul_comm γ]

def HeatWindows (P : Measure Ω) (F : Filtration ℝ≥0 m) (U : Ω → Slice) (J : Test → Ω → ℝ)
    (a γ q : ℝ) (T : ℝ≥0) (B : ℝ≥0∞) :=
  ∀ r : ℝ, (T:ℝ) < r → ∀ x, ∃ M : ℝ → Ω → ℝ,
    Measurable (maximum 0 T M) ∧
    (∀ᵐ ω ∂P, J (onTime T (MildKernel.φ r x)) ω = M T ω - M 0 ω) ∧
    WindowInputs P {G | MeasurableSet[F 0] G}
      (maximum 0 T M) (energy a 0 T (heatInput U γ r x)) a q B

theorem measurable_heat_energy (a γ r x : ℝ) (T : ℝ≥0) (hu : Measurable (Function.uncurry U)) :
    Measurable (energy a 0 T (heatInput U γ r x)) := by
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => heatKernel (r-p.1.2) (x-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.sub (measurable_snd.comp measurable_fst))) ?_ measurable_const
    fun_prop
  have hU := hu.comp (show Measurable (fun p : (Ω × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)
  have he : Measurable (fun p : (Ω × ℝ) × ℝ => ‖heatInput U γ r x p.1.2 p.1.1 p.2‖ₑ ^ a) :=
    (hm.mul ((NNReal.continuous_coe.measurable.comp hU).pow_const γ)).eNorm.pow_const _
  exact (he.lintegral_prod_right' (ν:=volume)).lintegral_prod_right' (ν:=volume.restrict (Ioc 0 (T:ℝ)))

theorem smoothed_of_windows (path : Paths.PathData P F a μ X u)
    (op : Operator P X T J) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hq : 0 < q) (hqa : q ≤ a*p) (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (hi : LMass P (field u) (a*γ)) (mild : ScaledMild P (field u) μ a γ p K)
    (windows : HeatWindows P F (field u) J a γ q T B) :
    SmoothedBound P μ J T (scaling a γ) γ q (rootC a p q B (boundC a (a*γ) p K)).toReal := by
  intro r hr x
  have hr0 := T.val_nonneg.trans_lt hr
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hu := field_measurable F path.predictable
  have hm : Measurable (fun ω => scaleClock a γ r x (field u ω)) :=
    (measurable_cost _ _ _ (scaled_measurable r (scaling a γ) hu)).lintegral_prod_right'
      (ν:=unitBox.restrict univ)
  have hA := scaled_moment ha ha' hg hg' hp hk hu hi mild hr0 x
  have hp0 := zero_lt_one.trans_le hp
  have hf := ae_lt_top (hm.pow_const p) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (boundC_finite _ _ _ _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩)) hA)
  obtain ⟨M,hmax,hend,hwin⟩ := windows r hr x
  have henergy := heat_energy ha hg0 hg' hr x hu
  have hfinite : ∀ᵐ ω ∂P, energy a 0 T (heatInput (field u) γ r x) ω < ⊤ := by
    filter_upwards [hf] with ω h
    exact lt_of_le_of_lt (henergy ω) (ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg ha0.le ENNReal.ofReal_ne_top).lt_top
      ((ENNReal.rpow_lt_top_iff_of_pos hp0).mp h))
  have hw := (noise_clock_window P (F 0) (F.le _) le_rfl T.val_nonneg _ _ hfinite hmax
    (measurable_heat_energy _ _ _ _ _ hu) hwin).2.1
  apply norm_from_clock ha hp hq hqa (div_nonneg (HeatStart.nonneg _ _ _) (by positivity)) hg0
    (by positivity) hb (boundC_finite _ _ _ _) hm hA
  · have hpos := sub_pos.mpr hr
    let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun y => heatKernel (r-T) (x-y),(continuous_heatKernel hpos).comp
        (continuous_const.sub continuous_id)⟩ (heatKernel (r-T) 0) (by
          intro y z
          rw [Real.dist_eq,abs_le]
          dsimp
          constructor <;> linarith [heatKernel_nonneg (r-T) (x-y),
            heatKernel_nonneg (r-T) (x-z),heatKernel_le_at_zero hpos (x-y),heatKernel_le_at_zero hpos (x-z)])
    apply (((pairing_measurable g).comp (path.adapted.measurable (i:=T))).sub
      (measurable_const (a:=HeatStart.evolve μ r x))).aestronglyMeasurable.congr
    filter_upwards [op.smoothed path.cadlag path.initial hr x] with ω h
    exact sub_eq_iff_eq_add'.mpr h
  · apply le_trans _ (hw.trans (mul_le_mul_right (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (henergy ω) (by positivity : 0 ≤ q/a)) B))
    apply lintegral_mono_ae
    filter_upwards [hend] with ω h
    rw [h]
    exact ENNReal.rpow_le_rpow (le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc 0 (T:ℝ) from
      ⟨T.val_nonneg,le_rfl⟩) le_rfl) hq.le

end G17Closed.Weighted
