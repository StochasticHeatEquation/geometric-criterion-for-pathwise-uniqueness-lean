import Unified.ClockCutoff
import Joint.Recovery
import SHEClosed.Conditional.SmoothTests

open MeasureTheory Filter Set Unified SHEClosed.Conditional
open scoped Topology NNReal CompactlySupported
namespace SHEClosed.Joint

noncomputable def cutoff : ℕ → C_c(ℝ,ℝ) := fun n =>
  ⟨⟨Clock.test n, (Clock.test_smooth n).1.continuous⟩, (Clock.test_smooth n).2⟩

theorem cutoff_spec :
    (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoff n)) ∧
    (∀ n y, 0 ≤ cutoff n y ∧ ‖cutoff n y‖ ≤ 1) ∧
    (∀ y, Tendsto (fun n => cutoff n y) atTop (𝓝 1)) ∧
    (∀ n y, cutoff n y = cutoff 0 (y / (n+1 : ℝ))) := by
  refine ⟨fun n => (Clock.test_smooth n).1, fun n y => ⟨Clock.test_nonneg n y,?_⟩,?_,?_⟩
  · change ‖Clock.test n y‖ ≤ 1
    rw [Real.norm_of_nonneg (Clock.test_nonneg n y)]
    exact Clock.bump.le_one
  · intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
    exact (Clock.test_core hn).symm
  · intro n y
    change Clock.test n y = Clock.test 0 _
    simp [Clock.test,div_eq_mul_inv,mul_comm]

theorem cutoff_initial (μ : FiniteMeasure ℝ) :
    Tendsto (fun n => ∫ x, cutoff n x ∂μ) atTop (𝓝 (μ.toMeasure.real univ)) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ.toMeasure)
    (F:=fun n x => cutoff n x) (f:=fun _ => (1:ℝ)) (fun _ => 1)
    (fun n => (cutoff n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => (cutoff_spec.2.1 n x).2) (ae_of_all _ cutoff_spec.2.2.1)
  simpa using h

theorem cutoff_drift {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {w : E → ℝ} (hw : Integrable w ν) (y : E → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Set E),
      ‖∫ p in s, w p * deriv (deriv (cutoff n)) (y p) ∂ν‖ ≤
        (∫ p, ‖w p‖ ∂ν) * (C / ((n:ℝ)+1)^2) := by
  obtain ⟨C,hC,h⟩ := Clock.test_second_bound
  refine ⟨C,hC,fun n s => ?_⟩
  rw [← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (integral_mono_measure (Measure.restrict_le_self (s:=s) (μ:=ν))
    (ae_of_all _ fun p => mul_nonneg (norm_nonneg _) (by positivity)) (hw.norm.mul_const _))
  exact integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _)
    (hw.norm.mul_const _).restrict (ae_of_all _ fun p => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (h n (y p)) (norm_nonneg _))

theorem cutoff_tail {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {w : E → ℝ} (hw : Integrable w ν) {y : E → ℝ} (hy : Measurable y)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => ∫ p, (1 - cutoff n (y p))^a * w p ∂ν) atTop (𝓝 0) := by
  rw [← integral_zero E ℝ (μ:=ν)]
  apply tendsto_integral_of_dominated_convergence (fun p => ‖w p‖) _ hw.norm
  · intro n
    filter_upwards with p
    have h := cutoff_spec.2.1 n (y p)
    have hl := le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ h.2 : |cutoff n (y p)| ≤ 1)
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hl) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (sub_nonneg.mpr hl)
      (sub_le_self _ h.1) ha.le)
  · filter_upwards with p
    have h : Tendsto (fun n => 1 - cutoff n (y p)) atTop (𝓝 0) := by
      simpa using (cutoff_spec.2.2.1 (y p)).const_sub (1:ℝ)
    simpa [Real.zero_rpow ha.ne'] using
      (((Real.continuousAt_rpow_const _ a (Or.inr ha.le)).tendsto.comp h).mul_const (w p))
  · intro n
    exact ((measurable_const.sub ((cutoff n).continuous.measurable.comp hy)).pow_const
      a).aestronglyMeasurable.mul hw.aestronglyMeasurable

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem recover_smooth (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → (C_c(ℝ,ℝ)) → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω))
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, IsCadlag (Y ω f))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, f x ∂(v ω s.toNNReal)) = Y ω f s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ t, Measurable[G t] (fun ω => Y ω f t))
    (control : CutoffControl P (fun n ω => Y ω (cutoff n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ) (u : Paths.Field Ω)
    (hi : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Y ω f 0 = ∫ x, f x ∂μ)
    (hg : α = 2 → (∀ᵐ ω ∂P, Continuous (M ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y ω f))
    (hv : Measurable (fun p : Ω × ℝ => v p.1 p.2.toNNReal))
    (hdens : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (v p.1 p.2.toNNReal : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1)) :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = M ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y ω f t) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  obtain ⟨d,hd,hsm⟩ := smooth_dense
  let F := Sum.elim d cutoff
  have hf : DenseTests F := by
    intro g ε he
    obtain ⟨i,h⟩ := hd g ε he
    exact ⟨Sum.inl i,h⟩
  have hs : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (F i) := Sum.rec hsm cutoff_spec.1
  obtain ⟨X,ha,h0,hc,hg',he,hl,hu⟩ := recover_left P G hf v M (fun ω i => Y ω (F i))
    hm (fun i => hy _ (hs i)) hmv (fun i => hyv _ (hs i)) ham (fun i => hay _ (hs i))
    Sum.inr (fun n y => (cutoff_spec.2.1 n y).2) cutoff_spec.2.2.1 control μ α u
    (fun i => hi _ (hs i)) (fun h => (hg h).1.and
      (ae_all_iff.mpr fun i => (hg h).2 _ (hs i))) hv hdens
  refine ⟨X,ha,h0,hc,hg',he.mono (fun _ h => h.mass),?_,hl,hu⟩
  intro f h
  filter_upwards [he,hy f h,hyv f h] with ω hw hcad hval
  have hcont := (hc ω).isRightContinuous.continuous_comp
    (FiniteMeasure.continuous_integral f.toBoundedContinuousFunction)
  intro t
  apply sub_eq_zero.mp
  refine right_closed_of_ae (f := fun r => (∫ x, f x ∂(X r ω)) - Y ω f r)
    (fun r => (hcont r).sub (hcad.isRightContinuous r)) (S := {0}) isClosed_singleton ?_ t
  filter_upwards [hw.density,hval] with s hd' hs'
  change (∫ x, f x ∂(X s.toNNReal ω)) - Y ω f s.toNNReal = 0
  rw [hd',hs',sub_self]


noncomputable def horizon (T : ℝ≥0) :=
  (volume.restrict (Ioc 0 (T:ℝ))).prod (volume : Measure ℝ)
instance (T : ℝ≥0) : SFinite (horizon T) := by unfold horizon; infer_instance

noncomputable def tailNorm (T : ℝ≥0) (a : ℝ) (b : Ω → ℝ × ℝ → ℝ) (n : ℕ) (ω : Ω) :=
  (∫ p, (1 - cutoff n p.2)^a * |b ω p|^a ∂horizon T)^(1/a : ℝ)

/-- Supply the weak difference at each cutoff and the stopped noise estimate.
No convergence of mass coordinates or tail clocks is assumed. -/
theorem control_of_decomposition (P : Measure Ω) (μ : FiniteMeasure ℝ)
    (W : ℕ → Ω → ℝ≥0 → ℝ) (M : Ω → ℝ≥0 → ℝ) (a : ℝ) (ha : 0 < a)
    (w b : Ω → ℝ × ℝ → ℝ) (hw : Measurable (Function.uncurry w))
    (hb : Measurable (Function.uncurry b))
    (hi : ∀ T, ∀ᵐ ω ∂P, Integrable (w ω) (horizon T) ∧
      Integrable (fun p => |b ω p|^a) (horizon T))
    (N : ℕ → Ω → ℝ≥0 → ℝ)
    (diff : ∀ n, ∀ᵐ ω ∂P, ∀ t, W n ω t - M ω t =
      ((∫ x, cutoff n x ∂μ) - μ.toMeasure.real univ) +
      1/2 * (∫ p, w ω p * deriv (deriv (cutoff n)) p.2 ∂horizon t) + N n ω t)
    (C : ℝ) (tail : ∀ (T : ℝ≥0) (n : ℕ) (δ η : ℝ), 0 < δ → 0 < η →
      P {ω | ∃ t ≤ T, δ < |N n ω t|} ≤
        P {ω | η ≤ tailNorm T a b n ω} + ENNReal.ofReal (C * η / δ)) :
    CutoffControl P W M := by
  intro T
  obtain ⟨L,hL,hbound⟩ := Clock.test_second_bound
  let D (n : ℕ) (ω : Ω) := |(∫ x, cutoff n x ∂μ) - μ.toMeasure.real univ| +
    1/2 * ((∫ p, ‖w ω p‖ ∂horizon T) * (L / ((n:ℝ)+1)^2))
  refine ⟨D,tailNorm T a b,N,C,?_,?_,?_,?_,?_,tail T⟩
  · intro n
    have hm : Measurable (fun ω => ∫ p, ‖w ω p‖ ∂horizon T) :=
      (hw.norm.stronglyMeasurable.integral_prod_right' (ν:=horizon T)).measurable
    exact (measurable_const.add (measurable_const.mul (hm.mul measurable_const))).aestronglyMeasurable
  · intro n
    have hm : Measurable (fun p : Ω × ℝ × ℝ =>
        (1 - cutoff n p.2.2)^a * |b p.1 p.2|^a) :=
      ((measurable_const.sub ((cutoff n).continuous.measurable.comp
        (measurable_snd.comp measurable_snd))).pow_const a).mul ((continuous_abs.measurable.comp hb).pow_const a)
    exact ((hm.stronglyMeasurable.integral_prod_right' (ν:=horizon T)).measurable.pow_const
      (1/a : ℝ)).aestronglyMeasurable
  · filter_upwards with ω
    have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have h' := tendsto_const_nhds.div_atTop (a:=L) ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h)
    simpa [D] using (((cutoff_initial μ).sub_const (μ.toMeasure.real univ)).abs.add
      ((h'.const_mul (∫ p, ‖w ω p‖ ∂horizon T)).const_mul (1/2:ℝ)))
  · filter_upwards [hi T] with ω h
    have hp : 0 < 1/a := by positivity
    simpa only [Function.comp_def,tailNorm,Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).tendsto.comp (cutoff_tail h.2 measurable_snd ha)
  · intro n
    filter_upwards [diff n, hi T] with ω h h' t ht
    have hle : horizon t ≤ horizon T :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (show (t:ℝ) ≤ T from ht)) le_rfl) le_rfl
    have hcost : ‖∫ p, w ω p * deriv (deriv (cutoff n)) p.2 ∂horizon t‖ ≤
        (∫ p, ‖w ω p‖ ∂horizon T) * (L / ((n:ℝ)+1)^2) := by
      rw [← integral_mul_const]
      apply (norm_integral_le_integral_norm _).trans
      apply le_trans _ (integral_mono_measure hle
        (ae_of_all _ fun p => mul_nonneg (norm_nonneg _) (by positivity)) (h'.1.norm.mul_const _))
      exact integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _)
        ((h'.1.norm.mul_const _).mono_measure hle) (ae_of_all _ fun p => by
          simp only [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound n p.2) (norm_nonneg _))
    rw [Real.dist_eq,h]
    apply (abs_add_le _ _).trans
    apply add_le_add_left
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (by norm_num))

end SHEClosed.Joint
