import DS5Terminal

/-! A jointly measurable representative constructed only from an adapted
    càdlàg process. The endpoint laws may be given separately for each t. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified SheTheorem SHEClosed.Conditional DS5.Moments
open scoped NNReal ENNReal BoundedContinuousFunction
namespace DS5.Box
set_option maxHeartbeats 200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {u : Paths.Field Ω}
  {g : Ω → FiniteMeasure ℝ} {γ q K : ℝ}

def delay (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem delay_pos (n : ℕ) : 0 < delay n := by unfold delay; positivity

theorem delay_zero : Tendsto delay atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def sample (t : ℝ≥0) (n : ℕ) : ℝ≥0 := ((t:ℝ) - delay n).toNNReal

theorem sample_lt {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : sample t n < t := by
  simpa only [sample,Real.toNNReal_coe] using
    (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.mpr ht)).mpr (sub_lt_self _ (delay_pos n))

theorem sample_tendsto {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (sample t) atTop (𝓝[<] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (sample_lt ht)⟩
  have h := (tendsto_const_nhds (x := (t:ℝ))).sub delay_zero
  rw [sub_zero] at h
  change Tendsto (fun n => ((t:ℝ) - delay n).toNNReal) atTop (𝓝 t)
  simpa only [Real.toNNReal_coe,Function.comp_def] using (continuous_real_toNNReal.tendsto _).comp h

def slice (X : Paths.Process Ω) (δ : ℝ) (x : ℝ) (p : Ω × ℝ≥0) : ℝ :=
  HeatStart.evolve (X ((p.2:ℝ)-δ).toNNReal p.1) δ x

theorem slice_meas (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun s => X s ω))
    {δ : ℝ} (hδ : 0 < δ) :
    Measurable (Function.uncurry (slice X δ)) := by
  refine measurable_uncurry_of_continuous_of_measurable (u:=slice X δ) ?_ ?_
  · intro p
    rw [continuous_iff_continuousAt]
    intro x
    exact (HeatStart.joint_continuous (X ((p.2:ℝ)-δ).toNNReal p.1) hδ x).comp
      (f:=fun y => (δ,y)) (continuous_const.prodMk continuous_id).continuousAt
  intro x
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => heatKernel δ (x-y),(continuous_heatKernel hδ).comp
      (continuous_const.sub continuous_id)⟩ (heatKernel δ 0) (by
        intro y z
        rw [Real.dist_eq,abs_le]
        dsimp
        constructor <;> linarith [heatKernel_nonneg δ (x-y),heatKernel_nonneg δ (x-z),
          heatKernel_le_at_zero hδ (x-y),heatKernel_le_at_zero hδ (x-z)])
  let L := fun μ : FiniteMeasure ℝ => ∫ y, f y ∂μ
  have he := right_joint (g:=fun t ω => L (X t ω))
    (fun t => (pairing_measurable f).comp (hm t))
    (fun ω => (hc ω).isRightContinuous.continuous_comp (FiniteMeasure.continuous_integral f))
  have hz := he.comp (show Measurable (fun p : Ω × ℝ≥0 => (p.1,(p.2:ℝ)-δ)) by fun_prop)
  have fe (y : ℝ) : f y = heatKernel δ (x-y) := rfl
  simp only [Function.comp_def, L, fe] at hz
  exact hz

def terminal (X : Paths.Process Ω) : Paths.Field Ω :=
  fun t ω y => (liminf (fun n => slice X (delay n) y (ω,t)) atTop).toNNReal

theorem terminal_meas (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun s => X s ω)) :
    Measurable (fld (terminal X)) := by
  have hk (n : ℕ) : Measurable (fun p : Ω × XY => slice X (delay n) p.2.2 (p.1,p.2.1)) := by
    have hz := (slice_meas hm hc (delay_pos n)).comp
      (show Measurable (fun p : Ω × XY => (p.2.2,p.1,p.2.1)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry] using hz
  have h : Measurable (fun p : Ω × XY =>
      liminf (fun n => slice X (delay n) p.2.2 (p.1,p.2.1)) atTop) :=
    Measurable.liminf hk
  exact h.real_toNNReal.coe_nnreal_real

def smooth (X : Paths.Process Ω) (t : ℝ≥0) (y : ℝ) (s : ℝ≥0) (ω : Ω) :=
  HeatStart.evolve (X s ω) ((t:ℝ)-s) y

omit m in
theorem slice_eventually {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (ω : Ω)
    (he : ∀ s, X s ω = Y s ω) :
    ∀ᶠ n in atTop, slice X (delay n) y (ω,t) = smooth Y t y (sample t n) ω := by
  filter_upwards [delay_zero.eventually (gt_mem_nhds (NNReal.coe_pos.mpr ht))] with n hn
  have hd : (t:ℝ) - sample t n = delay n := by
    rw [sample,Real.coe_toNNReal _ (sub_nonneg.mpr (le_of_lt hn)),sub_sub_cancel]
  rw [smooth,hd,← he]
  rfl

#print axioms slice_meas
#print axioms terminal_meas
#print axioms slice_eventually
end DS5.Box
