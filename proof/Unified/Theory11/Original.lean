import Unified.RenewCompose
import Unified.Theory11.Reverse

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

open Unified.Shift
variable {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}
  (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

def original (τ : Ω → ℝ≥0) (X : Ω → Path D) (ω : Ω) (s : ℝ≥0) :=
  if τ ω ≤ s then X ω (s - τ ω) else 0

omit m in
lemma original_add (τ : Ω → ℝ≥0) (X : Ω → Path D) (ω : Ω) (s : ℝ≥0) :
    original τ X ω (τ ω+s) = X ω s := by simp [original]

lemma elapsed_read (hx : Regular (filtration hτ) a X) (s : ℝ≥0) :
    let σ := fun ω => s - τ ω
    ∃ hσ : IsStoppingTime (filtration hτ) (fun ω => (σ ω : WithTop ℝ≥0)),
      Measurable[hσ.measurableSpace] (fun ω => X ω (σ ω)) := by
  let σ := fun ω => s - τ ω
  have hm : Measurable[filtration hτ 0] σ := by
    have hi := initial_measurable hτ
    let : MeasurableSpace Ω := filtration hτ 0
    exact measurable_const.sub hi
  have hσ : IsStoppingTime (filtration hτ) (fun ω => (σ ω : WithTop ℝ≥0)) := by
    intro u
    simp only [WithTop.coe_le_coe]
    exact (filtration hτ).mono bot_le _ (hm measurableSet_Iic)
  have hd := halt_adapted hx.adapted hx.paths hσ
  have he (ω) (r : ℝ≥0) (h : σ ω ≤ r) :
      haltPath X (fun w => (σ w : WithTop ℝ≥0)) ω r = X ω (σ ω) := by
    change X ω (min (σ ω) r) = _
    rw [min_eq_left h]
  refine ⟨hσ,?_⟩
  intro B hB
  apply (hσ.measurableSet _).mpr
  constructor
  · have hh := (le_iSup (fun r => filtration hτ r) s) _ (hd s hB)
    have hh' (ω) := he ω s (show σ ω ≤ s from tsub_le_self)
    simpa only [hh'] using hh
  · intro u
    convert (hd u hB).inter (hσ u) using 1
    ext ω
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,WithTop.coe_le_coe]
    by_cases h : σ ω ≤ u
    · rw [he ω u h]
    · simp [h]

theorem original_adapted [F.IsRightContinuous] (hx : Regular (filtration hτ) a X) :
    Adapted F (fun s ω => original τ X ω s) := by
  intro s B hB
  obtain ⟨hσ,hh⟩ := elapsed_read hτ hx s
  rw [measurableSpace_compose hτ hσ] at hh
  have he := (((add_stopping hτ hσ).measurableSet _).mp (hh hB)).2 s
  have hcut : MeasurableSet[F s] {ω | τ ω ≤ s} := by
    simpa only [WithTop.coe_le_coe] using hτ s
  have eq (ω) : τ ω + (s - τ ω) ≤ s ↔ τ ω ≤ s := by
    exact ⟨fun h => le_self_add.trans h,fun h => (add_tsub_cancel_of_le h).le⟩
  simp only [WithTop.coe_le_coe,eq] at he
  by_cases h0 : 0 ∈ B
  · convert he.union hcut.compl using 1
    ext ω
    by_cases h : τ ω ≤ s <;> simp [original,h,h0]
  · convert he using 1
    ext ω
    by_cases h : τ ω ≤ s <;> simp [original,h,h0]

omit m in
lemma original_past {ω : Ω} {r : ℝ≥0} (hr : τ ω < r) (hc : IsCadlag (X ω)) :
    Tendsto (original τ X ω) (𝓝[<] r) (𝓝 (pre (X ω) (r-τ ω))) := by
  have ht : Tendsto (fun v => v - τ ω) (𝓝[<] r) (𝓝[<] (r-τ ω)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with v hv hp
    exact tsub_lt_tsub_right_of_le (show τ ω ≤ v from le_of_lt hp) (show v < r from hv)
  refine ((hc.tendsto_nhdsLT_leftLim _).comp ht).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with v hv
  exact (ite_eq_left (show τ ω ≤ v from le_of_lt hv)).symm

omit m in
lemma original_pre {ω : Ω} {r : ℝ≥0} (hr : τ ω < r) (hc : IsCadlag (X ω)) :
    pre (original τ X ω) r = pre (X ω) (r-τ ω) := by
  have : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨_,hr⟩
  exact leftLim_eq_of_tendsto (original_past hr hc)

omit m in
lemma original_cadlag (τ : Ω → ℝ≥0) (ω : Ω) (hc : IsCadlag (X ω)) :
    IsCadlag (original τ X ω) := by
  constructor
  · intro r
    change Tendsto (original τ X ω) (𝓝[>] r) (𝓝 (original τ X ω r))
    by_cases h : τ ω ≤ r
    · have ht : Tendsto (fun v => v - τ ω) (𝓝[>] r) (𝓝[≥] (r-τ ω)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousWithinAt,?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv using
          tsub_le_tsub_right (show r < v from hv).le _
      simp only [original,h,ite_true]
      refine ((continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous _)).tendsto.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (ite_eq_left (h.trans (show r < v from hv).le)).symm
    · simp only [original,h,ite_false]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with v hv
      exact (ite_eq_right (not_le.mpr (show v < τ ω from hv))).symm
  · intro r
    by_cases h : τ ω < r
    · exact ⟨_,original_past h hc⟩
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (ite_eq_right (not_le.mpr ((show v < r from hv).trans_le (le_of_not_gt h)))).symm


omit m in
lemma back_field (P : Model D) (τ : Ω → ℝ≥0) (h : ∀ ω, IsCadlag (X ω))
    (T : ℝ≥0) (ε M : ℝ) (i : ↥D) (ω : Ω) (p : Point) :
    back τ (field P 0 T ε M i X) (ω,p) =
      noise P (τ ω) (τ ω+T) ε M i (fun q => pre (original τ X ω) q.1 i) p := by
  by_cases hp : τ ω < p.1
  · have he : p.1 - τ ω ≤ T ↔ p.1 ≤ τ ω + T := by rw [tsub_le_iff_right,add_comm T]
    simp only [back,hp,ite_true,field,noise,mem_Ioc,tsub_pos_of_lt hp,he,original_pre hp (h ω)]
  · simp [back,noise,hp]

lemma map_clock (r u : ℝ≥0) :
    (clock.restrict (Ioc 0 u)).map (fun v => r + v) = clock.restrict (Ioc r (r+u)) := by
  have he : MeasurableEmbedding (fun v : ℝ≥0 => r + v) :=
    Continuous.measurableEmbedding (by fun_prop) (fun _ _ h => add_left_cancel h)
  have hm := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hh : clock.comap (fun v => r + v) = clock := by
    ext A hA
    rw [he.comap_apply,hm.comap_apply,hm.comap_apply]
    have hi : NNReal.toReal '' ((fun v => r + v) '' A) =
        ((r:ℝ) + ·) '' (NNReal.toReal '' A) := by
      rw [Set.image_image,Set.image_image]
      rfl
    rw [hi,image_add_left,measure_preimage_add]
  have hs : (fun v => r + v) '' Ioc 0 u = Ioc r (r+u) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨lt_add_of_pos_right _ hw.1,add_le_add_right hw.2 _⟩
    · intro hv
      exact ⟨v-r,⟨tsub_pos_of_lt hv.1,tsub_le_iff_right.mpr (by rw [add_comm u]; exact hv.2)⟩,
        add_tsub_cancel_of_le hv.1.le⟩
  conv_lhs => rw [← hh]
  rw [he.restrict_comap,he.map_comap,Measure.restrict_restrict he.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _),hs]

omit m in
lemma original_drift (P : Model D) (c : ℝ) (τ : Ω → ℝ≥0) (X : Ω → Path D)
    (i : ↥D) (ω : Ω) (u : ℝ≥0) :
    (∫ v in Ioc (τ ω) (τ ω+u), drift P c (original τ X ω v) i ∂clock) =
      ∫ v in Ioc 0 u, drift P c (X ω v) i ∂clock := by
  have he : MeasurableEmbedding (fun v : ℝ≥0 => τ ω + v) :=
    Continuous.measurableEmbedding (by fun_prop) (fun _ _ h => add_left_cancel h)
  rw [← map_clock,he.integral_map]
  simp only [original_add]


end Unified.Theory11
