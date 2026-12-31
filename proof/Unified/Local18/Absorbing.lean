import Unified.Local18.Upper
import Unified.RenewDensityBorel

/-!
Fixed-time extension from nonzero starts. The event below unfolds to
CriticalGeometry.detects 0 1 (24c8b2aa), with the actual state reading from
RenewDensityBorel. Measurability of the event remains the external
detectsMeas theorem. No common pathwise exceptional set in time is used.
-/
noncomputable section
open MeasureTheory Set ProbabilityTheory SheTheorem Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def readProfile (η : FM) (x : ℝ) : ℝ≥0 := recoveredProfile η x

def unitEvent : Set FM :=
  {η | (frontier {x | (recoveredProfile η x : ℝ) = 0} ∩
    Ioo ((0 : ℝ) - 1) (0 + 1)).Nonempty}

theorem profile_joint :
    Measurable (fun p : FM × ℝ => (readProfile p.1 p.2 : ℝ)) :=
  NNReal.continuous_coe.measurable.comp
    (continuous_eval.measurable.comp ((measurable_recover.comp measurable_fst).prodMk measurable_snd))

theorem reads_recovered {η : FM} (h : η ∈ regularMeasures) :
    readsUnit unitEvent readProfile η :=
  ⟨(recoveredProfile η).continuous, recover_spec h, Iff.rfl⟩

theorem regular_zero : (0 : FM) ∈ regularMeasures :=
  ⟨fun _ => 0, continuous_const, by simp [Paths.densityMeasure]⟩

theorem profile_zero (x : ℝ) : readProfile 0 x = 0 := by
  have h : (fun y => recoveredProfile 0 y) = (fun _ => (0 : ℝ≥0)) :=
    Paths.density_unique (recoveredProfile 0).continuous continuous_const
      ((recover_spec regular_zero).symm.trans (by simp [Paths.densityMeasure]))
  exact congrFun h x

theorem no_hit_zero : (0 : FM) ∉ unitEvent := by
  intro h
  have b := positive_mass_of_hit (reads_recovered regular_zero) h
  simp at b

theorem hitBox_nonzero {L : ℝ} (hl : 0 < L) {η : FM}
    (h : L⁻¹ ≤ moment η 1 ∧ moment η 128 ≤ L) : η ≠ 0 := by
  rintro rfl
  have b := (inv_pos.mpr hl).trans_le h.1
  simp [moment] at b

/-- A single strictly positive heat test detects the zero measure, including
singular finite measures. -/
theorem heat_zero_iff (η : FM) :
    HeatStart.evolve η 1 0 = 0 ↔ η = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : 0 < HeatStart.evolve η 1 0 := by
      rw [HeatStart.evolve, integral_pos_iff_support_of_nonneg
        (fun _ => heatKernel_nonneg _ _) (HeatStart.slice_integrable η zero_lt_one 0),
        show Function.support (fun y : ℝ => heatKernel 1 (0 - y)) = univ by
          ext y; simp [(heatKernel_pos zero_lt_one _).ne']]
      exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr (fun e => hn (Subtype.ext e)))
    exact hp.ne' h
  rintro rfl
  simp [HeatStart.evolve]

/-- Equality of finite measures is a countable measurable test, even
without choosing a topology on the terminal state space. -/
theorem measurable_state_eq : MeasurableEq FM := by
  let r (μ : FM) (q : ℚ) := (μ : Measure ℝ) (Iic (q : ℝ))
  have hm (q : ℚ) : Measurable (fun μ => r μ q) :=
    (Measure.measurable_coe measurableSet_Iic).comp measurable_subtypeVal
  have eq : diagonal FM = ⋂ q : ℚ, {z : FM × FM | r z.1 q = r z.2 q} := by
    ext z
    rw [mem_diagonal_iff, mem_iInter]
    refine ⟨fun h q => congrArg (fun μ => r μ q) h, fun h => Subtype.ext ?_⟩
    change (z.1 : Measure ℝ) = (z.2 : Measure ℝ)
    apply Measure.ext_of_Iic
    intro a
    obtain ⟨q, hq, hgt, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
    let S := fun n => Iic (q n : ℝ)
    have ha : Antitone S := fun _ _ hmn => Iic_subset_Iic.mpr (by exact_mod_cast hq.antitone hmn)
    have hs : (⋂ n, S n) = Iic a := by
      ext x
      rw [mem_iInter, mem_Iic]
      exact ⟨fun h => ge_of_tendsto ht (Filter.Eventually.of_forall h),
        fun h n => h.trans (hgt n).le⟩
    rw [← hs]
    have lim (μ : FM) := tendsto_measure_iInter_atTop (μ := (μ : Measure ℝ))
      (fun _ => measurableSet_Iic.nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
    exact tendsto_nhds_unique (lim z.1) ((lim z.2).congr'
      (Filter.Eventually.of_forall fun n => (show r z.1 (q n) = r z.2 (q n) from h (q n)).symm))
  constructor
  rw [eq]
  exact MeasurableSet.iInter fun q =>
    measurableSet_eq_fun ((hm q).comp measurable_fst) ((hm q).comp measurable_snd)

attribute [local instance] measurable_state_eq

variable {Q : Kernel FM FM} [IsMarkovKernel Q]

/-- The t = s = 1, x = 0, μ = 0 instance of the heat mean identity suffices.
It is used only for the law at the specified terminal time. -/
theorem zero_law_from_mean
    (i : Integrable (fun η => HeatStart.evolve η 1 0) (Q 0))
    (mean : (∫ η, HeatStart.evolve η 1 0 ∂Q 0) = HeatStart.evolve 0 2 0) :
    Q 0 = Measure.dirac 0 := by
  have hm : (∫ η, HeatStart.evolve η 1 0 ∂Q 0) = 0 := by
    simpa [HeatStart.evolve] using mean
  have a := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun η => HeatStart.nonneg η 1 0) i).mp hm
  have e : id =ᵐ[Q 0] (fun _ => (0 : FM)) :=
    a.mono fun η h => (heat_zero_iff η).mp h
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using Measure.map_congr e

/-- A measurable deterministic lower state gives the ordered joint law
on its graph. This also works for the diagonal and the zero map. -/
theorem ordered_graph (P : Measure FM) [IsProbabilityMeasure P]
    (g : FM → FM) (mg : Measurable g) (ord : ∀ η, (g η : Measure ℝ) ≤ (η : Measure ℝ)) :
    ∃ J : Measure (FM × FM), IsProbabilityMeasure J ∧
      J.map Prod.fst = P ∧ J.map Prod.snd = P.map g ∧
      ∀ᵐ z ∂J, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ) := by
  let f := fun η => (η,g η)
  have mf : Measurable f := measurable_id.prodMk mg
  refine ⟨P.map f, (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance,
    (Measure.map_map measurable_fst mf).trans Measure.map_id, Measure.map_map measurable_snd mf, ?_⟩
  have a : ∀ᵐ z ∂P.map f, z.2 = g z.1 :=
    (ae_map_iff mf.aemeasurable (measurableSet_eq_fun measurable_snd (mg.comp measurable_fst))).mpr
      (ae_of_all _ fun _ => rfl)
  filter_upwards [a] with z hz
  rw [hz]
  exact ord _

/-- Both trivial corners have explicit couplings. Only pairs with
nonzero lower state and nonzero added measure require comparison. -/
theorem terminalOrder_of_nonzero (zero : Q 0 = Measure.dirac 0)
    (h : ∀ μ ν : FM, μ ≠ 0 → ν ≠ 0 → ∃ P : Measure (FM × FM), IsProbabilityMeasure P ∧
      P.map Prod.fst = Q (μ + ν) ∧ P.map Prod.snd = Q μ ∧
      ∀ᵐ z ∂P, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)) :
    terminalOrder Q := by
  intro μ ν
  by_cases hm : μ = 0
  · subst μ
    rw [zero_add, zero]
    simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using
      (ordered_graph (Q ν) (fun _ => 0) measurable_const (fun _ => bot_le))
  by_cases hn : ν = 0
  · subst ν
    rw [add_zero]
    simpa only [Measure.map_id] using (ordered_graph (Q μ) id measurable_id (fun _ => le_rfl))
  exact h μ ν hm hn

omit [IsMarkovKernel Q] in
theorem survival_of_nonzero {A R : ℝ} (zero : Q 0 = Measure.dirac 0)
    (hs : ∀ μ : FM, μ ≠ 0 → ∀ a b : ℝ, b - a = 1 →
      (Q μ).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
        A * ∫ y, (∫ x in Ioo (a - 4 * R) (b + 4 * R), heatKernel 1 (y - x)) ∂(μ : Measure ℝ)) :
    unitIntervalSurvival Q A R := by
  intro μ a b hab
  by_cases hm : μ = 0
  · subst μ
    simp [zero, measureReal_def, Measure.dirac_apply]
  exact hs μ hm a b hab

end Unified.Local18
