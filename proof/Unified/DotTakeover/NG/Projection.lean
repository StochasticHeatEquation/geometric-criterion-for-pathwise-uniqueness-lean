import Unified.DotTakeover.NG.Loss
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {d : ℕ} {f : Fin d → ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

def proj (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (f : Fin d → ℝ → ℝ)
    (r : ℝ≥0) (ω : Ω) : Vec d := fun i => readAt X σ (f i) r ω

def mart (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0)
    (f : Fin d → ℝ → ℝ) (r : ℝ≥0) (ω : Ω) : Vec d := fun i => noise μ X σ (f i) r ω

def physical (X : Paths.Process Ω) (f : Fin d → ℝ → ℝ) (p : Ω × ℝ) : Vec d :=
  fun i => Gaussian.pair (preState X p) (f i)

def origin (μ : FiniteMeasure ℝ) (f : Fin d → ℝ → ℝ) : Vec d := fun i => Gaussian.pair μ (f i)

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem proj_adapted (H : Paths.PathData P F 2 μ X u) (hσ : IsStoppingTime F σ)
    (hf : ∀ i, Gaussian.IsTest (f i)) : Adapted F (proj X σ f) := by
  intro r
  have hm (i) : Measurable[F r] (readAt X σ (f i) r) := by
    have h := (read_adapted H hσ (hf i) r).measurable
    rw [Real.toNNReal_coe] at h
    exact h
  let : MeasurableSpace Ω := F r
  exact measurable_pi_iff.mpr hm

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem proj_zero (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0)
    (f : Fin d → ℝ → ℝ) :
    proj X σ f 0 =ᵐ[P] fun _ => origin μ f := by
  filter_upwards [H.initial] with ω h
  have hz := le_antisymm (endTime_le σ 0 ω) bot_le
  funext i
  simp [proj,readAt,hz,h,origin]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem proj_pre (H : Paths.PathData P F 2 μ X u) (hσ : IsStoppingTime F σ)
    (f : Fin d → ℝ → ℝ) :
    ∀ᵐ p ∂stopped P σ, proj X σ f (clock p) p.1 = physical X f p := by
  have hc := (fst_stop hσ).ae (H.gaussian rfl)
  rw [stopped_as_restrict hσ] at hc ⊢
  filter_upwards [hc,ae_restrict_mem ((measurableSet_lt (measurable_const (a := (0:ℝ)))
    measurable_snd).inter (cut_measurable hσ))] with p hp h
  have hl : preState X p = X p.2.toNNReal p.1 :=
    (hp.continuousAt.continuousWithinAt (s := Iic p.2.toNNReal)).leftLim_eq
  have he : endTime σ p.2.toNNReal p.1 = p.2.toNNReal := by
    rw [endTime,min_eq_left h.2,WithTop.untopA_eq_untop WithTop.coe_ne_top]
    rfl
  funext i
  simp only [proj,clock,readAt,Real.toNNReal_coe,he,physical,hl]

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem proj_paths (H : Paths.PathData P F 2 μ X u)
    (a j : ℝ) (n : ℕ) (T t : ℝ≥0) (hf : ∀ i, Gaussian.IsTest (f i)) :
    let σ := shapeStop X u a j n T t
    ∃ C, 0 ≤ C ∧ ∀ᵐ ω ∂P, Continuous (fun r => proj X σ f r ω) ∧
      ∀ r, ‖proj X σ f r ω‖ ≤ C := by
  intro σ
  choose C hC hc using (fun i => read_paths H a j n T t (hf i))
  have hs : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨_,hs,?_⟩
  filter_upwards [ae_all_iff.mpr hc] with ω h
  exact ⟨continuous_pi fun i => (h i).1.comp NNReal.continuous_coe,
    fun r => (pi_norm_le_iff_of_nonneg hs).mpr fun i =>
      ((h i).2 r).trans (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i))⟩

theorem projection_data (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : ∀ i, Gaussian.IsTest (f i)) :
    let σ := shapeStop X u a (2*γ) n T t
    ∃ B, 0 ≤ B ∧ ∀ᵐ ω ∂P, Regular
      (fun r => proj X σ f r ω) (fun r => mart μ X σ f r ω) B := by
  intro σ
  obtain ⟨D,hD,hd⟩ := proj_paths S.paths a (2*γ) n T t hf
  choose C hc using fun i => bounded S ha n T t (hf i)
  choose A hA hb using fun i => drift_paths S.paths a (2*γ) n T t (hf i)
  let B := max D (max (∑ i, C i) (∑ i, A i))
  have hB := hD.trans (show D ≤ B from le_max_left ..)
  have hC (i) : C i ≤ B := (Finset.single_le_sum (f := C) (fun i _ => (hc i).pos)
    (Finset.mem_univ i)).trans ((le_max_left ..).trans (le_max_right ..))
  have hA' (i) : A i ≤ B := (Finset.single_le_sum (f := A) (fun i _ => hA i)
    (Finset.mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨B,hB,?_⟩
  filter_upwards [hd,ae_all_iff.mpr fun i => (hc i).paths,ae_all_iff.mpr hb,
    ae_all_iff.mpr fun i => noise_eq S.paths σ (f i)] with ω hy hn hv he
  refine ⟨continuous_pi fun i => (hn i).1,fun r =>
    ⟨(hy.2 r).trans (le_max_left ..),(pi_norm_le_iff_of_nonneg hB).mpr fun i =>
      ((hn i).2.2.2 r).1.trans (hC i)⟩,?_⟩
  intro l r hlr
  have hr := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlr)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB hr)).mpr
  intro i
  have heq : (proj X σ f r ω - (proj X σ f l ω +
      (mart μ X σ f r ω - mart μ X σ f l ω))) i =
      Theory09.driftAt X σ (f i) r ω - Theory09.driftAt X σ (f i) l ω := by
    simp only [Pi.sub_apply,Pi.add_apply,proj,mart,split_read μ,Real.toNNReal_coe,he i]
    ring
  rw [heq]
  exact ((hv i).2.2 _ _ (NNReal.coe_nonneg l) hlr).trans (mul_le_mul_of_nonneg_right (hA' i) hr)

theorem weight_data (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : ∀ i, Gaussian.IsTest (f i))
    {G : Vec d → ℝ} (hg : Continuous G) :
    let σ := shapeStop X u a (2*γ) n T t
    let H := fun r ω => G (proj X σ f r ω)
    Adapted F H ∧ (∃ D, ∀ᵐ ω ∂P, Continuous (fun r => H r ω) ∧ ∀ r, |H r ω| ≤ D) ∧
      ∀ r, Integrable (H r) P := by
  intro σ H
  have hm : Adapted F H := fun r => hg.measurable.comp
    (proj_adapted S.paths (shapeStop_time S.paths ha _ n T t) hf r)
  obtain ⟨B,_,hb⟩ := proj_paths S.paths a (2*γ) n T t hf
  obtain ⟨D,hd⟩ := (isCompact_closedBall (0 : Vec d) B).exists_bound_of_continuousOn
    hg.continuousOn
  have hh : ∀ᵐ ω ∂P, Continuous (fun r => H r ω) ∧ ∀ r, |H r ω| ≤ D := by
    filter_upwards [hb] with ω h
    exact ⟨hg.comp h.1,fun r => hd _ (by simpa using h.2 r)⟩
  exact ⟨hm,⟨D,hh⟩,fun r => Integrable.of_bound
    ((hm r).mono (F.le _) le_rfl).aestronglyMeasurable D (hh.mono fun _ h => h.2 r)⟩

end Unified.NG
