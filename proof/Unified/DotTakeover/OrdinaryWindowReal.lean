import Unified.DotTakeover.OrdinaryWindowActual
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open OrdinaryWindowLR
open ClosedWindow (chance chance_physical terminal)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

def ordinaryRealAverage (s k c C : ℝ) (Q : ProbabilityMeasure FM) : ℝ :=
  (1/4)*(∫ x in Icc (-2:ℝ) 2, (chance s k x (Icc c C) Q).toReal)

theorem chance_meas_center {s : ℝ} (hs : 0 < s) (k c C : ℝ) (Q : ProbabilityMeasure FM) :
    Measurable (fun x => chance s k x (Icc c C) Q) := by
  exact measurable_measure_prodMk_left (ν:=(Q : Measure FM))
    (measurableSet_Icc.preimage (ClosedWindow.read_cont hs k).measurable)

theorem chance_int_center {s : ℝ} (hs : 0 < s) (k c C : ℝ) (Q : ProbabilityMeasure FM) :
    IntegrableOn (fun x => (chance s k x (Icc c C) Q).toReal) (Icc (-2:ℝ) 2) := by
  let V := volume.restrict (Icc (-2:ℝ) 2)
  have : IsFiniteMeasure V := ⟨by dsimp [V]; rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]; finiteness⟩
  have hm := (chance_meas_center hs k c C Q).ennreal_toReal
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (chance_le_one s k x (Icc c C) Q)

theorem chance_average_real {s : ℝ} (hs : 0 < s) (k c C : ℝ) (Q : ProbabilityMeasure FM) :
    ordinaryAverage (fun x => chance s k x (Icc c C) Q) =
      ENNReal.ofReal (ordinaryRealAverage s k c C Q) := by
  unfold ordinaryAverage ordinaryRealAverage
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/4:ℝ)),
    ofReal_integral_eq_lintegral_ofReal (chance_int_center hs k c C Q)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp_rw [ENNReal.ofReal_toReal (chance_finite _ _ _ _ _)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (4:ℝ))]
  norm_num

theorem real_average_nonneg (s k c C : ℝ) (Q : ProbabilityMeasure FM) :
    0 ≤ ordinaryRealAverage s k c C Q := by
  unfold ordinaryRealAverage
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => ENNReal.toReal_nonneg)

theorem real_average_le_one {s : ℝ} (hs : 0 < s) (k c C : ℝ) (Q : ProbabilityMeasure FM) :
    ordinaryRealAverage s k c C Q ≤ 1 := by
  have h : ordinaryAverage (fun x => chance s k x (Icc c C) Q) ≤ 1 := by
    unfold ordinaryAverage
    have hm : (∫⁻ x in Icc (-2:ℝ) 2, chance s k x (Icc c C) Q) ≤ ∫⁻ x in Icc (-2:ℝ) 2, 1 :=
      lintegral_mono (fun x => chance_le_one s k x (Icc c C) Q)
    refine (show (4:ℝ≥0∞)⁻¹*(∫⁻ x in Icc (-2:ℝ) 2, chance s k x (Icc c C) Q) ≤
      (4:ℝ≥0∞)⁻¹*(∫⁻ x in Icc (-2:ℝ) 2, 1) by gcongr).trans ?_
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    norm_num
  rw [chance_average_real hs k c C Q] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (1:ℝ))).mp (by simpa using h)

theorem physical_average_indicator {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {X : Paths.Process Ω} (ad : Adapted F X) (v : ℝ≥0)
    {s : ℝ} (hs : 0 < s) (k c C : ℝ) :
    ordinaryRealAverage s k c C (P.toProbabilityMeasure.map (X v)) =
      (1/4)*(∫ x in Icc (-2:ℝ) 2,
        ∫ w, ({w | s^(-k)*HeatStart.evolve (X v w) s x ∈ Icc c C} : Set Ω).indicator (fun _ => (1:ℝ)) w ∂P) := by
  unfold ordinaryRealAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [chance_physical hs isClosed_Icc ad]
  have me : MeasurableSet {w | s^(-k)*HeatStart.evolve (X v w) s x ∈ Icc c C} :=
    measurableSet_Icc.preimage (((ClosedWindow.heat_fixed_center s x hs).measurable.comp
      ((ad v).mono (F.le v) le_rfl)).const_mul _)
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]

/-- The ENNReal proof and the real-valued manuscript limsup over all starts
are equivalent on these genuine probability averages. -/
theorem real_limsup_transfer {s : ℝ} (hs : 0 < s) (k c C : ℝ)
    (Q : ℕ → FM → ProbabilityMeasure FM) {B : ℝ} (hB : 0 ≤ B)
    (h : limsup (fun n => ⨆ μ : FM, ordinaryAverage (fun x => chance s k x (Icc c C) (Q n μ))) atTop
      ≤ ENNReal.ofReal B) :
    limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (Q n μ)) atTop ≤ B := by
  let g := fun n μ => ordinaryRealAverage s k c C (Q n μ)
  have hlo n μ : 0 ≤ g n μ := real_average_nonneg _ _ _ _ _
  have hhi n μ : g n μ ≤ 1 := real_average_le_one hs _ _ _ _
  have hbdd n : BddAbove (Set.range (g n)) := ⟨1, by rintro _ ⟨μ,rfl⟩; exact hhi n μ⟩
  have low n : 0 ≤ ⨆ μ, g n μ := (hlo n 0).trans (le_ciSup (hbdd n) 0)
  have high n : (⨆ μ, g n μ) ≤ 1 := ciSup_le (hhi n)
  change limsup (fun n => ⨆ μ, g n μ) atTop ≤ B
  have hbup : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n => ⨆ μ, g n μ) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall high)
  apply (limsup_le_iff (isCoboundedUnder_le_of_le atTop low) hbup).mpr
  intro y hy
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  have hzpos : 0 < z := hB.trans_lt hz
  have hh : ENNReal.ofReal B < ENNReal.ofReal z := (ENNReal.ofReal_lt_ofReal_iff hzpos).mpr hz
  have hef := (limsup_le_iff').mp h _ hh
  filter_upwards [hef] with n hn
  refine (ciSup_le fun μ => ?_).trans_lt hzy
  have hμ := (le_iSup (fun μ : FM => ordinaryAverage (fun x => chance s k x (Icc c C) (Q n μ))) μ).trans hn
  rw [chance_average_real hs k c C (Q n μ)] at hμ
  exact (ENNReal.ofReal_le_ofReal_iff hzpos.le).mp hμ

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.chance_average_real
#print axioms Unified.DotTakeover.OrdinaryWindowActual.physical_average_indicator
#print axioms Unified.DotTakeover.OrdinaryWindowActual.real_limsup_transfer
