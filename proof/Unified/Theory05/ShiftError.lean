import Unified.Theory05.ShiftAverage

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {J : ℕ → Field Ω}

theorem energy_bound (p : PredictableField F H) (g : Global P H) (t : ℝ≥0) :
    eLpNorm (energy H t) 1 P ≤ ENNReal.ofReal (‖g.toLp _‖ ^ 2) := by
  have hm := (p.measurable_pathEnergy t).mono (F.le t) le_rfl
  have hm' : AEStronglyMeasurable (energy H t) P := hm.ennreal_toReal.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm',
    Noise.toLp_sq,ofReal_integral_eq_lintegral_ofReal g.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [← Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [p.totalEnergy_eq]
  apply lintegral_mono
  intro ω
  change ‖energy H t ω‖ₑ ≤ _
  rw [energy,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_toReal_le.trans
  unfold pathEnergy spatialEnergy
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (μ := volume)
    (s := Ioc (0:ℝ) t)) (le_refl (fun s => ∫⁻ x, ‖zeroExtendField H (s,ω,x) ^ 2‖ₑ)))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [zeroExtendField,hs.1.le]

omit m in
theorem extend_sub (H K : Field Ω) :
    zeroExtendField (H - K) = zeroExtendField H - zeroExtendField K := by
  funext z
  simp only [Pi.sub_apply,zeroExtendField]
  split <;> simp

theorem sub_pred (a : PredictableField F H) (b : PredictableField F K) :
    PredictableField F (H - K) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub a b

theorem errors (h : Approx P J H) (pj : ∀ i, PredictableField F (J i))
    (ph : PredictableField F H) (gj : ∀ i, Global P (J i)) (gh : Global P H) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => energy (J n - H) t) atTop (0 : Ω → ℝ) := by
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ gj _ gh).mpr h
  have hn := (hl.sub (tendsto_const_nhds (x := gh.toLp _))).norm
  rw [sub_self,norm_zero] at hn
  have he := (ENNReal.continuous_ofReal.tendsto _).comp (hn.pow 2)
  simp only [Function.comp_def,sq,zero_mul,ENNReal.ofReal_zero] at he
  simp only [← sq] at he
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le) ?_
  intro n
  have g : Global P (J n - H) := by unfold Global; rw [extend_sub]; exact (gj n).sub gh
  have hb := energy_bound (sub_pred (pj n) ph) g t
  have hx : g.toLp _ = (gj n).toLp _ - gh.toLp _ := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (extend_sub _ _))
  rw [hx] at hb
  simpa only [sub_zero] using hb

omit [IsProbabilityMeasure P] in
theorem transfer (hQ : Q ≪ P) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) P)
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure Q f atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).mono_ac hQ)).mpr
  intro k hk
  obtain ⟨j,hj,hlim⟩ := (h.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨j,hj,hlim.filter_mono hQ.ae_le⟩

theorem integrals (W : WhiteNoise P F) (h : Approx P J H)
    (pj : ∀ i, PredictableField F (J i)) (ph : PredictableField F H)
    (gj : ∀ i, Global P (J i)) (gh : Global P H) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => ⇑(integralUpTo W (pj n) (gj n) t)) atTop
      (⇑(integralUpTo W ph gh t)) := by
  have hx (K : Field Ω) : zeroExtendField (timeWindow 0 t K) =
      {z : ℝ × Ω × ℝ | z.1.toNNReal ∈ Ioc 0 t}.indicator (zeroExtendField K) := by
    funext z
    by_cases hz : z.1.toNNReal ∈ Ioc 0 t
    · rw [indicator_of_mem (show z ∈ {v : ℝ × Ω × ℝ | v.1.toNNReal ∈ Ioc 0 t} from hz)]
      simp only [zeroExtendField,timeWindow,ite_eq_left hz]
    · rw [indicator_of_notMem (show z ∉ {v : ℝ × Ω × ℝ | v.1.toNNReal ∈ Ioc 0 t} from hz)]
      simp only [zeroExtendField,timeWindow,ite_eq_right hz,ite_self]
  apply tendstoInMeasure_of_tendsto_Lp
  unfold integralUpTo predictableIntegral
  apply (closureIntegral W).continuous.continuousAt.tendsto.comp
  apply tendsto_subtype_rng.mpr
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun i => timeWindow_memLp (gj i) 0 t)
    _ (timeWindow_memLp gh 0 t)).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  dsimp only
  rw [hx,hx,Pi.sub_def,← Set.indicator_sub]
  exact eLpNorm_indicator_le _ ((measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc
    |>.nullMeasurableSet)

end Shift
end Theory05.Walsh
