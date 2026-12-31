import Unified.DotTakeover.G04CutoffR22

open MeasureTheory Set Filter Unified
open scoped BoundedContinuousFunction NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Lock

variable {Ω : Type*} {V : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {T t : ℝ≥0} {ω : Ω}

/-- A version held exactly constant from the combined terminal time. -/
def hold (V : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) : Paths.Process Ω :=
  fun t ω => V (min t (endTime T σ ω)) ω

theorem live (h : t ≤ endTime T σ ω) : hold V σ T t ω = V t ω := by
  rw [hold,min_eq_left h]

theorem held (h : endTime T σ ω ≤ t) : hold V σ T t ω = V (endTime T σ ω) ω := by
  rw [hold,min_eq_right h]

theorem cadlag (h : IsCadlag (fun s => V s ω)) :
    IsCadlag (fun s => hold V σ T s ω) := by
  constructor
  · intro t
    rcases lt_or_ge t (endTime T σ ω) with e|e
    · rw [ContinuousWithinAt,live e.le]
      apply (h.isRightContinuous t).tendsto.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)] with a ha
      exact (live (le_of_lt ha)).symm
    rw [ContinuousWithinAt,held e]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (held (e.trans (le_of_lt ha))).symm
  intro t
  rcases le_or_gt t (endTime T σ ω) with e|e
  · refine ⟨_,(h.tendsto_nhdsLT_leftLim t).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (live ((le_of_lt ha).trans e)).symm
  refine ⟨V (endTime T σ ω) ω,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with a ha
  exact (held (le_of_lt ha)).symm

theorem pre_eq (h : IsCadlag (fun s => V s ω)) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) (endTime T σ ω)) : pre (hold V σ T) ω x = pre V ω x := by
  have ht : x.toNNReal ≤ endTime T σ ω := Real.toNNReal_le_iff_le_coe.mpr hx.2
  have ho := Real.toNNReal_pos.mpr hx.1
  let : (𝓝[<] x.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ho⟩
  unfold pre
  congr 1
  apply leftLim_eq_of_tendsto
  apply (h.tendsto_nhdsLT_leftLim _).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (live ((le_of_lt ha).trans ht)).symm

def grid (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(n+1)
def upper (n : ℕ) (s : ℝ≥0) : ℝ≥0 := grid n ⌈(s:ℝ)*(n+1)⌉₊

theorem bounds (n : ℕ) (s : ℝ≥0) :
    s ≤ upper n s ∧ (upper n s : ℝ) ≤ (s:ℝ)+1/(n+1:ℝ) := by
  have ha := Nat.le_ceil ((s:ℝ)*(n+1))
  have hb := Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)*(n+1) by positivity)
  have h : 0 < (n:ℝ)+1 := by positivity
  rw [← NNReal.coe_le_coe]
  simp only [upper,grid,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one]
  exact ⟨(le_div_iff₀ h).mpr ha,by rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']; linarith⟩

theorem approach (t s : ℝ≥0) (ht : s ≤ t) :
    Tendsto (fun n => min t (upper n s)) atTop (𝓝[≥] s) := by
  have hu : Tendsto (fun n => upper n s) atTop (𝓝 s) := by
    apply NNReal.tendsto_coe.mp
    have hl : Tendsto (fun n : ℕ => (s:ℝ) + 1 / (n+1:ℝ)) atTop (𝓝 (s:ℝ)) := by
      simpa using (tendsto_const_nhds (x:=(s:ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => NNReal.coe_le_coe.mpr (bounds n s).1) (fun n => (bounds n s).2)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => le_min ht (bounds n s).1⟩
  simpa only [min_eq_right ht] using (tendsto_const_nhds (x:=t)).min hu

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem time_meas (h : IsStoppingTime F σ) (t T : ℝ≥0) :
    Measurable[F t] (fun ω => min t (endTime T σ ω)) := by
  apply measurable_of_Iic
  intro a
  by_cases e : min t T ≤ a
  · have he : (fun ω => min t (endTime T σ ω)) ⁻¹' Iic a = univ := by
      ext ω
      exact iff_of_true ((min_le_min_left t (show endTime T σ ω ≤ T from min_le_left _ _)).trans e)
        trivial
    rw [he]; exact MeasurableSet.univ
  have ht := lt_of_not_ge e
  have he : (fun ω => min t (endTime T σ ω)) ⁻¹' Iic a = {ω | σ ω ≤ a} := by
    ext ω
    change min t (endTime T σ ω) ≤ a ↔ σ ω ≤ a
    simp only [min_le_iff,(lt_min_iff.mp ht).1.not_ge,false_or]
    rw [← WithTop.coe_le_coe,coe_end,min_le_iff,WithTop.coe_le_coe,
      or_iff_right (lt_min_iff.mp ht).2.not_ge]
  rw [he]
  exact F.mono (lt_min_iff.mp ht).1.le _ (h a)

theorem weak_limit [F.IsComplete P] {Z : ℕ → Ω → FiniteMeasure ℝ}
    {Y : Ω → FiniteMeasure ℝ} (hm : ∀ n, Measurable[F t] (Z n))
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) : Measurable[F t] Y := by
  have hi (f : ℝ →ᵇ ℝ≥0) : Measurable[F t] (fun ω => ∫⁻ x, (f x : ℝ≥0∞) ∂(Y ω).toMeasure) := by
    have h (n : ℕ) : Measurable[F t] (fun ω => ∫⁻ x, (f x : ℝ≥0∞) ∂(Z n ω).toMeasure) := by
      let : MeasurableSpace Ω := F t
      exact (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        (measurable_subtypeVal.comp (hm n))
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ((Measurable.liminf h) hA)
    filter_upwards [hc] with ω hω
    simp only [mem_preimage,(FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hω f).liminf_eq]
  let : MeasurableSpace Ω := F t
  have hclosed (S : Set ℝ) (hS : IsClosed S) : Measurable (fun ω => (Y ω).toMeasure S) := by
    let d (n : ℕ) := 1 / (n + 1:ℝ)
    have hd (n : ℕ) : 0 < d n := by unfold d; positivity
    apply measurable_of_tendsto_metrizable (fun n => hi (thickenedIndicator (hd n) S))
    exact tendsto_pi_nhds.mpr fun ω => tendsto_lintegral_thickenedIndicator_of_isClosed _
      hS hd (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hm' : Measurable (fun ω => (Y ω).toMeasure) :=
    Measurable.measure_of_isPiSystem (show (inferInstance : MeasurableSpace ℝ) = _ from borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hclosed (hclosed _ isClosed_univ)
  exact hm'.subtype_mk

theorem adapted [F.IsComplete P] (h : IsStoppingTime F σ) (ha : Adapted F V)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => V s ω)) (T : ℝ≥0) :
    Adapted F (hold V σ T) := by
  intro t
  let S ω := min t (endTime T σ ω)
  let Z (n : ℕ) (ω : Ω) := V (min t (upper n (S ω))) ω
  have hm (n : ℕ) : Measurable[F t] (Z n) := by
    have hS := time_meas h t T
    let : MeasurableSpace Ω := F t
    let g (ω : Ω) := ⌈(S ω:ℝ)*(n+1)⌉₊
    have hg : Measurable[F t] g :=
      ((measurable_coe_nnreal_real.comp hS).mul_const _).nat_ceil
    intro A hA
    have he : Z n ⁻¹' A = ⋃ k : ℕ, (g ⁻¹' {k}) ∩ V (min t (grid n k)) ⁻¹' A := by
      ext ω
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      exact ⟨fun hω => ⟨g ω,rfl,hω⟩,by rintro ⟨_,rfl,hω⟩; exact hω⟩
    rw [he]
    exact MeasurableSet.iUnion fun k => (hg (measurableSet_singleton _)).inter
      (F.mono (min_le_left t _) _ (ha _ hA))
  apply weak_limit (P:=P) hm
  filter_upwards [hc] with ω hω
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous (S ω))).tendsto.comp
    (approach t (S ω) (min_le_left _ _))

end G04.Dual.Lock
