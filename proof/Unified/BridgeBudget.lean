import Unified.PoissonBudget
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

def cost (x : ℝ) := min (‖x‖ₑ ^ 2) ‖x‖ₑ
theorem cost_cont : Continuous cost := by unfold cost; fun_prop
@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

def spent (a : Index) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :=
  ∫⁻ p in {p : Point | p.1 ≤ t}, cost (g (ω,p)) ∂intensity a

def LocalCost (a : Index) (P : Measure Ω) (g : Ω × Point → ℝ) : Prop :=
  ∀ T, ∀ᵐ ω ∂P, spent a g ω T < ∞

theorem spent_mono (a : Index) (g : Ω × Point → ℝ) (ω : Ω) : Monotone (spent a g ω) :=
  fun _ _ h => lintegral_mono_set (fun _ hp => le_trans hp h)

theorem spent_adapted (h : MarkedPredictable F g) (a : Index) (t : ℝ≥0) :
    Measurable[F t] (fun ω => spent a g ω t) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point => g (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    unfold MarkedPredictable at h
    have hcomp := Measurable.comp h (hu.prodMk measurable_snd.snd)
    exact hcomp
  have hs : MeasurableSet {p : Point | p.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  convert (cost_cont.measurable.comp hm).lintegral_prod_right'
    (ν := (intensity a).restrict {p | p.1 ≤ t}) using 1
  ext ω
  apply setLIntegral_congr_fun hs
  intro p hp
  simp [min_eq_left (show p.1 ≤ t from hp)]

def budget (a : Index) (g : Ω × Point → ℝ) (ω : Ω) :=
  (intensity a).withDensity (fun p => cost (g (ω,p)))

theorem spent_eq (a : Index) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :
    spent a g ω t = budget a g ω {p : Point | p.1 ≤ t} :=
  (withDensity_apply _ (measurableSet_le measurable_fst measurable_const)).symm

theorem spent_cont (ω : Ω) [IsFiniteMeasure (budget a g ω)] :
    Continuous (spent a g ω) := by
  have h (t : ℝ≥0) : MeasurableSet {p : Point | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have eq : spent a g ω = fun t => budget a g ω {p : Point | p.1 ≤ t} := funext (spent_eq a g ω)
  rw [eq, continuous_iff_continuousAt]
  intro t
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t) (h t) h ?_
  have hn : ∀ᵐ p ∂budget a g ω, p.1 ≠ t := by
    rw [ae_iff]
    exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (no_fixed_time a t))
  filter_upwards [hn] with p hp
  rcases lt_or_gt_of_ne hp with hlt|hgt
  · filter_upwards [lt_mem_nhds hlt] with r hr
    exact iff_of_true (le_of_lt hr) hlt.le
  · filter_upwards [gt_mem_nhds hgt] with r hr
    exact iff_of_false (not_le_of_gt hr) hgt.not_ge

theorem spent_zero (a : Index) (g : Ω × Point → ℝ) (ω : Ω) : spent a g ω 0 = 0 := by
  have h : intensity a {p : Point | p.1 ≤ 0} = 0 := by
    simpa [clockMass] using clockMass_zero a univ
  rw [spent,Measure.restrict_eq_zero.mpr h,lintegral_zero_measure]

theorem spent_pred (h : MarkedPredictable F g) (hb : ∀ ω, IsFiniteMeasure (budget a g ω)) (K : ℝ≥0∞) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | spent a g p.2 p.1 ≤ K} := by
  let q := denseSeq ℝ≥0
  let C := fun ω => spent a g ω
  let B := fun n => Ioi (q n) ×ˢ {ω | K < C ω (q n)}
  have hb (n) : MeasurableSet[F.predictable] (B n) :=
    measurableSet_predictable_Ioi_prod
      (measurableSet_lt measurable_const (spent_adapted h a (q n)))
  have eq : {p : ℝ≥0 × Ω | spent a g p.2 p.1 ≤ K} = (⋃ n, B n)ᶜ := by
    ext ⟨t,ω⟩
    change C ω t ≤ K ↔ _
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · rintro ht ⟨n, hn, hgt⟩
      exact hgt.not_ge ((spent_mono a g _ (le_of_lt hn)).trans ht)
    · intro hn
      apply le_of_not_gt
      intro ht
      have ht0 : 0 < t := by
        apply lt_of_le_of_ne bot_le
        intro he
        rw [← he] at ht
        exact (spent_zero a g ω).le.not_gt (lt_of_le_of_lt bot_le ht)
      have hm : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
      have hc : Continuous (C ω) := spent_cont ω
      have he : ∀ᶠ r in 𝓝[<] t, K < C ω r :=
        (hc.continuousWithinAt (s := Iio t)).eventually (lt_mem_nhds ht)
      obtain ⟨r,hr,hr'⟩ := (he.and self_mem_nhdsWithin).exists
      obtain ⟨_,⟨n,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between
        (show r < t from hr')
      exact hn ⟨n,hu,hr.trans_le (spent_mono a g _ hl.le)⟩
  rw [eq]
  exact (MeasurableSet.iUnion hb).compl

def gate (a : Index) (g : Ω × Point → ℝ) (T : ℝ≥0) :=
  {z : Ω × Point | z.2.1 ≤ T ∧ spent a g z.1 z.2.1 ≤ 1}

theorem gate_pred (h : MarkedPredictable F g) (hb : ∀ ω, IsFiniteMeasure (budget a g ω)) (T : ℝ≥0) :
    MarkedPredictable F ((gate a g T).indicator g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  apply Measurable.indicator h
    (measurable_fst (β := ℝ × ℝ) ((ht measurableSet_Iic).inter (spent_pred h hb 1)))

theorem gate_le (ω : Ω) [IsFiniteMeasure (budget a g ω)] (T : ℝ≥0) :
    (∫⁻ p, cost ((gate a g T).indicator g (ω,p)) ∂intensity a) ≤ min 1 (spent a g ω T) := by
  let S := {p : Point | p.1 ≤ T ∧ spent a g ω p.1 ≤ 1}
  have hs : MeasurableSet S := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le ((spent_cont ω).measurable.comp measurable_fst) measurable_const)
  have he : (fun p => cost ((gate a g T).indicator g (ω,p))) =
      S.indicator (fun p => cost (g (ω,p))) := by
    ext p
    by_cases hp : p ∈ S <;> simp [indicator, gate, show (p.1 ≤ T ∧ spent a g ω p.1 ≤ 1) ↔ p ∈ S from Iff.rfl,hp]
  rw [he,lintegral_indicator hs,← withDensity_apply _ hs]
  change budget a g ω S ≤ _
  have hu : budget a g ω S ≤ spent a g ω T := by
    rw [spent_eq]
    exact measure_mono fun p hp => hp.1
  refine le_min (le_of_not_gt fun h => ?_) hu
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ T from bot_le)
    (spent_cont (a := a) (g := g) ω).continuousOn (show r ∈ _ from
      ⟨by rw [spent_zero]; exact bot_le, hr'.le.trans hu⟩)
  apply hr'.not_ge
  rw [← ht,spent_eq]
  apply measure_mono
  intro p hp
  exact le_of_not_gt (fun hgt => hr.not_ge ((ht.symm.le.trans (spent_mono a g ω hgt.le)).trans hp.2))

end Unified.Stable
