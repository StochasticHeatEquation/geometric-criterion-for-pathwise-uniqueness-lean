import Unified.DotTakeover.Survival.G19DiffRead

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

open TopologicalSpace Unified.Shift Unified.Shift.Endpoint

def cutTime (t r : ℝ) (z : ℝ≥0) := min (t-r/2) (max (t-r) (z:ℝ))

def cutPast (F : Filtration ℝ≥0 m) (t r : ℝ) : Filtration ℝ≥0 m :=
  ⟨fun z => F (cutTime t r z).toNNReal,
    fun _ _ h => F.mono (Real.toNNReal_mono (min_le_min le_rfl
      (max_le_max le_rfl (NNReal.coe_le_coe.mpr h)))),fun _ => F.le _⟩

def cutHeat (X : Paths.Process Ω) (t r : ℝ) (A : Set ℝ) (z : ℝ≥0) :=
  heatAt X t A (cutTime t r z)

/-- "sup >= B" in lower-cut form. Equality is included even if no time attains B. -/
def crossing (X : Paths.Process Ω) (t r : ℝ) (A : Set ℝ) (B : ℝ) :=
  {w | ∀ c : ℝ, c < B → ∃ u ∈ Icc (t-r) (t-r/2), c < heatAt X t A u w}

theorem crossing_elapsed (X : Paths.Process Ω) (t r : ℝ) (A : Set ℝ) (B : ℝ) (w : Ω) :
    w ∈ crossing X t r A B ↔
      ∀ c : ℝ, c < B → ∃ s ∈ Icc 0 (r/2),
        c < gapPair (X (t-r+s).toNNReal w) (r-s) A := by
  constructor
  · intro h c hc
    obtain ⟨u,⟨hl,hu⟩,p⟩ := h c hc
    refine ⟨u-(t-r),⟨by linarith,by linarith⟩,?_⟩
    rw [show t-r+(u-(t-r))=u by ring,show r-(u-(t-r))=t-u by ring]
    exact p
  intro h c hc
  obtain ⟨s,⟨hl,hu⟩,p⟩ := h c hc
  refine ⟨t-r+s,⟨by linarith,by linarith⟩,?_⟩
  rw [heatAt,show t-(t-r+s)=r-s by ring]
  exact p

theorem cut_start (hr : 0 < r) (rt : r ≤ t) : cutTime t r 0 = t-r := by
  rw [cutTime,NNReal.coe_zero,max_eq_left (sub_nonneg.mpr rt),min_eq_right (by linarith)]

theorem cut_range (hr : 0 < r) (z : ℝ≥0) : cutTime t r z ∈ Icc (t-r) (t-r/2) :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem cut_inc (t r : ℝ) : Monotone (cutTime t r) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (NNReal.coe_le_coe.mpr h))

theorem cut_meas (ad : Adapted F X) (hr : 0 < r) (A : Set ℝ) (t : ℝ) (z : ℝ≥0) :
    Measurable[cutPast F t r z] (cutHeat X t r A z) :=
  (pair_meas (sub_pos.mpr ((cut_range (t:=t) hr z).2.trans_lt
    (sub_lt_self t (half_pos hr)))) A).comp (ad _)

theorem cut_martingale (h : ReadingLaw P F X μ) (hr : 0 < r) (rt : r ≤ t)
    (ha : MeasurableSet A) {E : Set Ω} (me : MeasurableSet[F (t-r).toNNReal] E) :
    Martingale (cutHeat X t r A) (cutPast F t r) (P.restrict E) := by
  have lo (z) := (sub_nonneg.mpr rt).trans (cut_range (t:=t) hr z).1
  have hi (z) := (cut_range (t:=t) hr z).2.trans_lt (sub_lt_self t (half_pos hr))
  have int (z) : Integrable (cutHeat X t r A z) (P.restrict E) :=
    (h.current _ _ (lo z) (hi z) A ha).integrableOn
  refine ⟨fun z => (cut_meas h.ad hr A t z).stronglyMeasurable,fun {i j} ij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((cutPast F t r).le i) (int j)
    (fun _ _ _ => (int i).integrableOn) ?_
    (cut_meas h.ad hr A t i).stronglyMeasurable.aestronglyMeasurable).symm
  intro S ms _
  have me' : MeasurableSet[cutPast F t r i] E :=
    F.mono (Real.toNNReal_mono (cut_range (t:=t) hr i).1) _ me
  have mS := ms.inter me'
  rw [Measure.restrict_restrict ((cutPast F t r).le _ _ ms)]
  exact (h.mean _ _ (lo i) (hi i) A ha _ mS).trans
    (h.mean _ _ (lo j) (hi j) A ha _ ((cutPast F t r).mono ij _ mS)).symm

def obs (t r : ℝ) : ℕ → ℝ≥0
  | 0 => (t-r/2).toNNReal
  | n+1 => min (t-r/2).toNNReal (denseSeq ℝ n).toNNReal

theorem obs_le (t r : ℝ) (n : ℕ) : obs t r n ≤ (t-r/2).toNNReal := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

theorem observed (h : HeatRight P X) (hr : 0 < r) (rt : r ≤ t)
    (fin : volume A ≠ ∞) (B : ℝ) :
    ∀ᵐ w ∂P, w ∈ crossing X t r A B →
      ∀ c : ℝ, c < B → ∃ i, c < cutHeat X t r A (obs t r i) w := by
  filter_upwards [h] with w path
  intro hit c hc
  obtain ⟨u,⟨lo,hi⟩,hu⟩ := hit c hc
  have non := (sub_nonneg.mpr rt).trans lo
  rcases hi.eq_or_lt with eq|lt
  · subst u
    refine ⟨0,?_⟩
    rw [obs,cutHeat,cutTime,Real.coe_toNNReal _ non,min_eq_left (le_max_right _ _)]
    exact hu
  have pl := path t A fin u non (by linarith)
  obtain ⟨b,hb,inside⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' lt).mp
    (pl.eventually (lt_mem_nhds hu))
  have width := lt_min (show u < b from hb) lt
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr width)
  obtain ⟨l,z⟩ := hn
  obtain ⟨p,q⟩ := lt_min_iff.mp z
  refine ⟨n+1,?_⟩
  rw [obs,min_eq_right (Real.toNNReal_mono q.le),cutHeat,cutTime,
    Real.coe_toNNReal _ (non.trans l.le),max_eq_right (lo.trans l.le),min_eq_right q.le]
  exact inside ⟨l,p⟩

theorem crossing_meas [F.IsComplete P] (h : ReadPaths P F X μ) (hr : 0 < r)
    (rt : r ≤ t) (fin : volume A ≠ ∞) (B : ℝ) :
    MeasurableSet[F (t-r/2).toNNReal] (crossing X t r A B) := by
  let D := ⋂ n : ℕ, ⋃ i : ℕ, {w | B - lag n < cutHeat X t r A (obs t r i) w}
  have md : MeasurableSet[F (t-r/2).toNNReal] D := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_
    apply F.mono (Real.toNNReal_mono (cut_range (t:=t) hr (obs t r i)).2)
    exact measurableSet_lt measurable_const (cut_meas h.1.ad hr A t _)
  have eq : D =ᵐ[P] crossing X t r A B := by
    filter_upwards [observed h.2 hr rt fin B] with w hit
    change w ∈ D ↔ w ∈ crossing X t r A B
    constructor
    · intro hd c hc
      have hl : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (sub_pos.mpr hc))).exists
      obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hd n)
      exact ⟨_,cut_range hr (obs t r i),lt_trans (by linarith : c < B-lag n) hi⟩
    intro hw
    exact mem_iInter.mpr fun n => mem_iUnion.mpr (hit hw _ (sub_lt_self _ (lag_mem n).1))
  rw [← symmDiff_symmDiff_cancel_left D (crossing X t r A B)]
  exact md.symmDiff (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr eq) _)

theorem maximal_past (h : ReadPaths P F X μ) (hr : 0 < r) (rt : r ≤ t)
    (ha : MeasurableSet A) (fin : volume A ≠ ∞) (B : ℝ)
    {E : Set Ω} (me : MeasurableSet[F (t-r).toNNReal] E) :
    (P.restrict E).real (crossing X t r A B) * B ≤
      ∫ w in E, heatAt X t A (t-r) w ∂P := by
  have mart := cut_martingale h.1 hr rt ha me
  have l := Local18.running_maximum mart (t-r/2).toNNReal
    (ae_of_all _ fun _ => charge_nonneg _ _ _) (obs t r) (obs_le t r)
    (E:=crossing X t r A B) (B:=B) (fun c _ hc =>
      (ae_restrict_of_ae (observed h.2 hr rt fin B)).mono fun _ hw hit =>
        let ⟨i,hi⟩ := hw hit c hc
        ⟨i,hi.le⟩)
  rw [cutHeat,cut_start hr rt] at l
  exact l

theorem past_le {G : MeasurableSpace Ω} (le : G ≤ m) {f g : Ω → ℝ}
    (i : Integrable f P) (j : Integrable g P) (mg : StronglyMeasurable[G] g)
    (h : ∀ E : Set Ω, MeasurableSet[G] E → (∫ w in E, f w ∂P) ≤ ∫ w in E, g w ∂P) :
    P[f | G] ≤ᵐ[P] g := by
  apply ae_of_ae_trim le
  refine ae_le_of_forall_setIntegral_le
    (Integrable.trim le integrable_condExp stronglyMeasurable_condExp) (j.trim le mg) ?_
  intro E me _
  rw [← setIntegral_trim le stronglyMeasurable_condExp me, ← setIntegral_trim le mg me,
    setIntegral_condExp le i me]
  exact h E me

theorem terminal_past (h : ReadingLaw P F X μ) (hr : 0 < r) (rt : r ≤ t)
    (ha : MeasurableSet A) (hj : MeasurableSet J) (sub : J ⊆ A)
    {E : Set Ω} (me : MeasurableSet[F (t-r).toNNReal] E) :
    (∫ w in E, endRead X t J w ∂P) ≤ ∫ w in E, heatAt X t A (t-r) w ∂P := by
  have ht := hr.trans_le rt
  rw [h.mean _ _ (sub_nonneg.mpr rt) (sub_lt_self _ hr) A ha E me]
  exact integral_mono (h.terminal t ht J hj).integrableOn (h.terminal t ht A ha).integrableOn
    (fun _ => measureReal_mono sub)

theorem first_third [F.IsComplete P] (h : ReadPaths P F X μ) (hr : 0 < r) (rt : r ≤ t)
    (ha : MeasurableSet A) (fin : volume A ≠ ∞) (hj : MeasurableSet J) (sub : J ⊆ A)
    {B : ℝ} (hb : 0 < B) :
    let G := F (t-r).toNNReal
    let M := heatAt X t A (t-r)
    let C := crossing X t r A B
    (P[C.indicator (fun _ => (1:ℝ)) | G] ≤ᵐ[P] fun w => M w / B) ∧
      P[endRead X t J | G] ≤ᵐ[P] M := by
  have im := h.1.current _ _ (sub_nonneg.mpr rt) (sub_lt_self _ hr) A ha
  have mm : Measurable[F (t-r).toNNReal] (heatAt X t A (t-r)) :=
    (pair_meas (sub_pos.mpr (sub_lt_self _ hr)) A).comp (h.1.ad _)
  have mc := F.le _ _ (crossing_meas h hr rt fin B)
  refine ⟨past_le (F.le _) ((integrable_const _).indicator mc)
    (im.div_const B) (mm.div_const B).stronglyMeasurable ?_,
    past_le (F.le _) (h.1.terminal t (hr.trans_le rt) J hj) im mm.stronglyMeasurable
      (fun _ me => terminal_past h.1 hr rt ha hj sub me)⟩
  intro E me
  change (∫ w, (crossing X t r A B).indicator (1 : Ω → ℝ) w ∂P.restrict E) ≤
    ∫ w, heatAt X t A (t-r) w / B ∂P.restrict E
  rw [integral_indicator_one (μ := P.restrict E) mc, integral_div]
  exact (le_div_iff₀ hb).mpr (maximal_past h hr rt ha fin B me)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.cutTime
#print axioms SHEUnified.Group19.cutTime
#check @SHEUnified.Group19.cutPast
#print axioms SHEUnified.Group19.cutPast
#check @SHEUnified.Group19.cutHeat
#print axioms SHEUnified.Group19.cutHeat
#check @SHEUnified.Group19.crossing
#print axioms SHEUnified.Group19.crossing
#check @SHEUnified.Group19.crossing_elapsed
#print axioms SHEUnified.Group19.crossing_elapsed
#check @SHEUnified.Group19.cut_start
#print axioms SHEUnified.Group19.cut_start
#check @SHEUnified.Group19.cut_range
#print axioms SHEUnified.Group19.cut_range
#check @SHEUnified.Group19.cut_inc
#print axioms SHEUnified.Group19.cut_inc
#check @SHEUnified.Group19.cut_meas
#print axioms SHEUnified.Group19.cut_meas
#check @SHEUnified.Group19.cut_martingale
#print axioms SHEUnified.Group19.cut_martingale
#check @SHEUnified.Group19.obs
#print axioms SHEUnified.Group19.obs
#check @SHEUnified.Group19.obs_le
#print axioms SHEUnified.Group19.obs_le
#check @SHEUnified.Group19.observed
#print axioms SHEUnified.Group19.observed
#check @SHEUnified.Group19.crossing_meas
#print axioms SHEUnified.Group19.crossing_meas
#check @SHEUnified.Group19.maximal_past
#print axioms SHEUnified.Group19.maximal_past
#check @SHEUnified.Group19.past_le
#print axioms SHEUnified.Group19.past_le
#check @SHEUnified.Group19.terminal_past
#print axioms SHEUnified.Group19.terminal_past
#check @SHEUnified.Group19.first_third
#print axioms SHEUnified.Group19.first_third
#check @Unified.Local18.running_maximum
#print axioms Unified.Local18.running_maximum
#check @MeasureTheory.ae_le_of_forall_setIntegral_le
#print axioms MeasureTheory.ae_le_of_forall_setIntegral_le
