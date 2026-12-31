import SHEUnified.K1.Backward
import Unified.RenewBlock
import Unified.RegularWhiteStop

/-! Heat testing. Localized ports from 08 (strip evolution and pole laws),
05 and 09 (Hilbert mild limits), followed by the real-clock construction.
The auxiliary names live under K1 to keep the original modules independent. -/

/- StripTest -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}

/-- A deterministic moving test on the closed time strip. The bound includes
one spatial derivative so smooth spatial truncation has a uniform Laplacian. -/
structure StripTest (T : ℝ≥0) (f p : Family) (C : ℝ) : Prop where
  pos : 0 ≤ C
  smooth : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ContDiff ℝ ∞ (f s)
  time : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, HasDerivAt (fun r => f r x) (p s x) s
  cont : ContinuousOn (Function.uncurry f) (strip T)
  dx : ContinuousOn (fun z => deriv (f z.1) z.2) (strip T)
  lap : ContinuousOn (Function.uncurry (spaceDeriv f)) (strip T)
  dt : ContinuousOn (Function.uncurry p) (strip T)
  bound : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x,
    ‖f s x‖ ≤ C ∧ ‖deriv (f s) x‖ ≤ C ∧ ‖spaceDeriv f s x‖ ≤ C ∧ ‖p s x‖ ≤ C

theorem StripTest.restrict (h : StripTest T f p C) (ht : t ≤ T) : StripTest t f p C := by
  have hi : Icc (0:ℝ) (t:ℝ) ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc_right ht
  have hs : strip t ⊆ strip T := prod_mono hi Subset.rfl
  exact ⟨h.pos,fun s h' => h.smooth s (hi h'),fun s h' => h.time s (hi h'),
    h.cont.mono hs,h.dx.mono hs,h.lap.mono hs,h.dt.mono hs,fun s h' => h.bound s (hi h')⟩

theorem StripTest.good (h : StripTest T f p C) : Good (onTime T f) := by
  refine ⟨?_,C,fun z => ?_⟩
  · have he : onTime T f = (Prod.fst ⁻¹' Ioc 0 T).indicator
        (fun z : ℝ≥0 × ℝ => f (min (z.1:ℝ) T) z.2) := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T
      · simp [onTime,hz,min_eq_left (show (z.1:ℝ) ≤ T from hz.2)]
      · simp [onTime,hz]
    have hc : Continuous (fun z : ℝ≥0 × ℝ => f (min (z.1:ℝ) T) z.2) :=
      h.cont.comp_continuous (((NNReal.continuous_coe.comp continuous_fst).min
        continuous_const).prodMk continuous_snd)
        (fun z => ⟨⟨le_min z.1.val_nonneg T.val_nonneg,min_le_right ..⟩,mem_univ _⟩)
    rw [he]
    exact hc.measurable.indicator (measurable_fst measurableSet_Ioc)
  · by_cases hz : z.1 ∈ Ioc 0 T
    · rw [onTime,indicator_of_mem hz]
      exact (h.bound _ (time_mem hz.2) _).1
    · simpa [onTime,hz] using h.pos

theorem smooth_mul_dx {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    deriv (fun y => u y * v y) x = deriv u x * v x + u x * deriv v x :=
  (((hu.differentiable (by simp)) x).hasDerivAt.mul
    ((hv.differentiable (by simp)) x).hasDerivAt).deriv

theorem smooth_mul_lap {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    deriv (deriv (fun y => u y * v y)) x =
      deriv (deriv u) x * v x + deriv u x * deriv v x +
      (deriv u x * deriv v x + u x * deriv (deriv v) x) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hu).2
  have h₂ := (contDiff_infty_iff_deriv.mp hv).2
  rw [funext (smooth_mul_dx hu hv)]
  exact ((((h₁.differentiable (by simp)) x).hasDerivAt.mul
    ((hv.differentiable (by simp)) x).hasDerivAt).add
    (((hu.differentiable (by simp)) x).hasDerivAt.mul
    ((h₂.differentiable (by simp)) x).hasDerivAt)).deriv

theorem StripTest.mul (h : StripTest T f p C) (k : StripTest T g q D) :
    StripTest T (fun s x => f s x * g s x) (fun s x => p s x * g s x + f s x * q s x)
      (4*(C*D)) := by
  have ha := h.pos
  have hb := k.pos
  refine ⟨by positivity,fun s hs => (h.smooth s hs).mul (k.smooth s hs),
    fun s hs x => (h.time s hs x).mul (k.time s hs x),h.cont.mul k.cont,?_,?_,
    (h.dt.mul k.cont).add (h.cont.mul k.dt),fun s hs x => ?_⟩
  · exact ((h.dx.mul k.cont).add (h.cont.mul k.dx)).congr
      (fun z hz => smooth_mul_dx (h.smooth _ hz.1) (k.smooth _ hz.1) z.2)
  · exact (((h.lap.mul k.cont).add (h.dx.mul k.dx)).add
      ((h.dx.mul k.dx).add (h.cont.mul k.lap))).congr
      (fun z hz => smooth_mul_lap (h.smooth _ hz.1) (k.smooth _ hz.1) z.2)
  · obtain ⟨a,b,c,d⟩ := h.bound s hs x
    obtain ⟨e,i,j,l⟩ := k.bound s hs x
    have m {u v : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ D) : ‖u*v‖ ≤ C*D :=
      (norm_mul _ _).trans_le (mul_le_mul hu hv (norm_nonneg _) ha)
    have m₂ {u v : ℝ} (hu : ‖u‖ ≤ C*D) (hv : ‖v‖ ≤ C*D) : ‖u+v‖ ≤ C*D+C*D :=
      (norm_add_le ..).trans (add_le_add hu hv)
    have hp := mul_nonneg ha hb
    unfold spaceDeriv at *
    rw [smooth_mul_lap (h.smooth s hs) (k.smooth s hs),smooth_mul_dx (h.smooth s hs) (k.smooth s hs)]
    exact ⟨(m a e).trans (by linarith),(m₂ (m b e) (m a i)).trans (by linarith),
      (norm_add_le ..).trans ((add_le_add (m₂ (m c e) (m b i)) (m₂ (m b i) (m a j))).trans
        (by linarith)),(m₂ (m d e) (m a l)).trans (by linarith)⟩

end Unified.K1.Testing
end
end

/- StripLimit -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}

def trim (n : ℕ) (f : Family) : Family := fun s x => test n x * f s x

theorem test_strip (T : ℝ≥0) : ∃ D, ∀ n, StripTest T (fun _ => test n) (fun _ _ => 0) D := by
  obtain ⟨B,hB⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp bump.contDiff).2.continuous
  obtain ⟨A,hA,ha⟩ := test_second_bound
  refine ⟨max 1 (max B A),fun n => ?_⟩
  have hs := (test_smooth n).1
  have hd := (contDiff_infty_iff_deriv.mp hs).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  refine ⟨le_max_of_le_left zero_le_one,fun _ _ => hs,fun s _ x => hasDerivAt_const s _,
    (hs.continuous.comp continuous_snd).continuousOn,(hd.continuous.comp continuous_snd).continuousOn,
    (hdd.continuous.comp continuous_snd).continuousOn,continuousOn_const,fun s _ x => ?_⟩
  refine ⟨le_max_of_le_left ?_,le_max_of_le_right (le_max_of_le_left ?_),
    le_max_of_le_right (le_max_of_le_right ((ha n x).trans (div_le_self hA
      (one_le_pow₀ (by simp))))),by simp⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (test_nonneg _ _)]
    exact bump.le_one
  · let k := ((n:ℝ)+1)⁻¹
    rw [show deriv (test n) x = k * deriv bump (k*x) from deriv_comp_mul_left k bump x,
      norm_mul,Real.norm_of_nonneg (show 0 ≤ k by unfold k; positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by simp : (1:ℝ) ≤ n+1))).trans (hB _)

theorem StripTest.trims (h : StripTest T f p C) :
    ∃ D, ∀ n, Regular T (trim n f) (trim n p) D := by
  obtain ⟨B,hB⟩ := test_strip T
  refine ⟨4*(B*C),fun n => ?_⟩
  have hm := (hB n).mul h
  simp only [zero_mul,zero_add] at hm
  exact ⟨hm.pos,fun s hs => ⟨hm.smooth s hs,(test_smooth n).2.mul_right⟩,hm.time,
    hm.lap,hm.dt,fun s hs x => ⟨(hm.bound s hs x).1,(hm.bound s hs x).2.2.2,
      (hm.bound s hs x).2.2.1⟩⟩

theorem trim_eventually (f : Family) (s x : ℝ) :
    ∀ᶠ n : ℕ in atTop, trim n f s =ᶠ[𝓝 x] f s := by
  obtain ⟨k,hk⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop k] with n hn
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hk)] with y hy
  exact (congrArg (· * f s y) (test_core (hy.le.trans (Nat.cast_le.mpr hn)))).trans (one_mul _)

theorem pair_limit {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ} (μ : FiniteMeasure ℝ)
    (ha : ∀ n, Continuous (a n)) (hb : ∀ n x, ‖a n x‖ ≤ D)
    (he : ∀ x, ∀ᶠ n in atTop, a n x = b x) :
    Tendsto (fun n => pair μ (a n)) atTop (𝓝 (pair μ b)) := by
  unfold pair
  refine tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun n => (ha n).aestronglyMeasurable) (integrable_const D)
    (fun n => ae_of_all _ (hb n)) ?_
  filter_upwards with x
  exact tendsto_const_nhds.congr' ((he x).mono fun _ e => e.symm)

theorem trim_rates {Y : Trajectory} (hy : IsCadlag Y)
    (h : ∀ n, Regular T (trim n f) (trim n p) D)
    (hi : ∀ n, IntegrableOn (rate Y (trim n f) (trim n p)) (Ioc (0:ℝ) T)) :
    IntegrableOn (rate Y f p) (Ioc (0:ℝ) T) ∧
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, rate Y (trim n f) (trim n p) s)
      atTop (𝓝 (∫ s in Ioc (0:ℝ) T, rate Y f p s)) := by
  obtain ⟨L,hL⟩ := below_some_level hy T
  let K := ‖(1/2:ℝ)‖ * (D * L) + D * L
  let M := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  let a := fun n => rate Y (trim n f) (trim n p)
  have hk : Integrable (fun _ => K) M := integrableOn_const measure_Ioc_lt_top.ne
  have hb (n) : ∀ᵐ s ∂M, ‖a n s‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have bd := (h n).bound s (Ioc_subset_Icc_self hs)
    have hm := mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,ht⟩).le (h n).pos
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((pairing_bound (fun x => (bd x).2.2) _).trans hm) (norm_nonneg _)
    · exact (pairing_bound (fun x => (bd x).2.1) _).trans hm
  have ht : ∀ᵐ s ∂M, Tendsto (fun n => a n s) atTop (𝓝 (rate Y f p s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hx := Ioc_subset_Icc_self hs
    exact ((pair_limit (Y s.toNNReal) (fun n => section_cont (h n).lap hx)
      (fun n x => ((h n).bound s hx x).2.2)
      (fun x => (trim_eventually f s x).mono fun _ e => e.deriv.deriv.eq_of_nhds)).const_mul
        (1/2:ℝ)).add (pair_limit (Y s.toNNReal) (fun n => section_cont (h n).dt hx)
          (fun n x => ((h n).bound s hx x).2.1)
          (fun x => (trim_eventually p s x).mono fun _ e => e.eq_of_nhds))
  have hm (n) : AEStronglyMeasurable (a n) M := (hi n).aestronglyMeasurable
  refine ⟨hk.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hk hb ht⟩
  filter_upwards [ht,ae_all_iff.mpr hb] with s hs hh
  exact le_of_tendsto hs.norm (Eventually.of_forall hh)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {J : Test → Ω → ℝ}

theorem StripTest.dynamic (h : StripTest T f p C) (op : Mild.Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) f p) (Ioc (0:ℝ) T) ∧
      pair (X T ω) (f T) = pair (X 0 ω) (f 0) +
        (∫ s in Ioc (0:ℝ) T, rate (fun t => X t ω) f p s) + J (onTime T f) ω := by
  obtain ⟨D,hd⟩ := h.trims
  have hl : TendstoInMeasure P (fun n => J (onTime T (trim n f))) atTop (J (onTime T f)) := by
    refine op.limit (B := D) (fun n => ?_) (fun n z => ?_) h.good (fun z => ?_)
    · obtain ⟨_,hb⟩ := test_strip T
      exact ((hb n).mul h).good.1
    · by_cases hz : z.1 ∈ Ioc 0 T
      · rw [onTime,indicator_of_mem hz]
        exact ((hd n).bound _ (time_mem hz.2) _).1
      · simpa [onTime,hz] using (hd n).pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [trim_eventually f z.1 z.2] with n hn
      by_cases hz : z.1 ∈ Ioc 0 T
      · simpa only [onTime,indicator_of_mem hz] using hn.eq_of_nhds.symm
      · simp [onTime,hz]
  obtain ⟨k,hk,hj⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [hc,hj,ae_all_iff.mpr fun n => op.dynamic (hd n) hc] with ω hy hw he
  obtain ⟨hi,ht⟩ := trim_rates hy hd (fun n => (he n).1)
  have hh (ν : FiniteMeasure ℝ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      Tendsto (fun n => pair ν (trim n f s)) atTop (𝓝 (pair ν (f s))) :=
    pair_limit ν (fun n => ((hd n).test s hs).1.continuous)
      (fun n x => ((hd n).bound s hs x).1)
      (fun x => (trim_eventually f s x).mono fun _ e => e.eq_of_nhds)
  have lhs := (hh (X T ω) T (time_mem le_rfl)).comp hk.tendsto_atTop
  have rhs := ((hh (X 0 ω) 0 (left_mem_Icc.mpr T.val_nonneg)).add ht).comp hk.tendsto_atTop
  exact ⟨hi,tendsto_nhds_unique lhs ((rhs.add hw).congr'
    (Eventually.of_forall (fun n => (he (k n)).2.symm)))⟩

end Unified.K1.Testing
end
end

/- Evolution -/
section
open MeasureTheory Set Filter TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}

theorem StripTest.read_right (h : StripTest T f p C) {Y : Trajectory}
    (hy : IsCadlag Y) (ht : t < T) :
    Tendsto (fun r : ℝ≥0 => pair (Y r) (f r)) (𝓝[>] t) (𝓝 (pair (Y t) (f t))) := by
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    (h.smooth _ (time_mem ht.le)).continuous (fun x => (h.bound _ (time_mem ht.le) x).1)
      (hy.isRightContinuous t)
  have hm := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
    (hy.isRightContinuous t)
  have hd := (((NNReal.continuous_coe.continuousWithinAt (s := Ioi t) (x := t)).tendsto).sub
    (tendsto_const_nhds (x := (t:ℝ)))).norm
  rw [sub_self,norm_zero] at hd
  have hk := (hd.const_mul C).mul hm
  rw [mul_zero,zero_mul] at hk
  have hz : Tendsto (fun r : ℝ≥0 => pair (Y r) (f r) - pair (Y r) (f t)) (𝓝[>] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr
    have hi (s : ℝ≥0) (hs : s ≤ T) : Integrable (f s) (Y r : Measure ℝ) :=
      (integrable_const C).mono' (h.smooth _ (time_mem hs)).continuous.aestronglyMeasurable
        (ae_of_all _ (fun x => (h.bound _ (time_mem hs) x).1))
    unfold pair
    rw [← integral_sub (hi r hr.le) (hi t ht.le)]
    exact pairing_bound (g := fun x => f r x - f t x)
      (fun x => (convex_Icc (0:ℝ) (T:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => f s x) (f' := fun s => p s x)
        (fun s hs => (h.time s hs x).hasDerivWithinAt)
        (fun s hs => (h.bound s hs x).2.2.2) (time_mem ht.le) (time_mem hr.le)) _
  simpa only [pair,sub_add_cancel,zero_add] using hz.add hp

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- The event is independent of the read time and hence of every subsequent stop. -/
def Evolution (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (T : ℝ≥0) (f p : Family) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) f p) (Ioc (0:ℝ) T) ∧
    ∀ t : ℝ≥0, t ≤ T → pair (X t ω) (f t) = pair μ (f 0) +
      (∫ s in Ioc (0:ℝ) t, rate (fun r => X r ω) f p s) + I t ω

theorem StripTest.evolution (h : StripTest T f p C)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = μ)
    (hr : ∀ ω, ∀ s, Tendsto (fun r => I r ω) (𝓝[>] s) (𝓝 (I s ω)))
    (ho : ∀ t : ℝ≥0, t ≤ T → ∃ J, Mild.Operator P X t J ∧ J (onTime t f) =ᵐ[P] I t) :
    Evolution P μ X T f p I := by
  let d := fun ω => rate (fun s => X s ω) f p
  have he (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, IntegrableOn (d ω) (Ioc (0:ℝ) t) ∧
      pair (X t ω) (f t) = pair μ (f 0) + (∫ s in Ioc (0:ℝ) t, d ω s) + I t ω := by
    obtain ⟨J,hJ,he⟩ := ho t ht
    filter_upwards [hi,he,(h.restrict ht).dynamic hJ hc] with ω h0 heq hi'
    exact ⟨hi'.1,by rw [hi'.2,h0,heq]⟩
  filter_upwards [hc,he T le_rfl,ae_all_iff.mpr fun n =>
    he (min (denseSeq ℝ≥0 n) T) (min_le_right ..)] with ω hy hT hd
  refine ⟨hT.1,fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · exact hT.2
  have hp := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hT.1)
  have hm : Tendsto (fun r : ℝ≥0 => (r:ℝ)) (𝓝[>] t) (𝓝[Icc 0 (T:ℝ)] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with r hr
    exact time_mem hr.le
  have hv := ((hp _ (time_mem hlt.le)).tendsto.comp hm).const_add (pair μ (f 0))
  apply tendsto_nhds_unique_of_frequently_eq (h.read_right hy hlt) (hv.add (hr ω t))
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu hlt))
  have heq := (hd n).2
  rw [min_eq_left (lt_min_iff.mp hn.2).2.le] at heq
  exact ⟨_,hsub ⟨hn.1,(lt_min_iff.mp hn.2).1⟩,heq⟩

/-- Same formula as K1.Poisson.endTime, including a possible infinite stop. -/
def stopRead (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :=
  (min (t : WithTop ℝ≥0) (σ ω)).untopA

theorem Evolution.stopped (h : Evolution P μ X T f p I) :
    ∀ᵐ ω ∂P, ∀ (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0), t ≤ T →
      let r := stopRead σ t ω
      pair (X r ω) (f r) = pair μ (f 0) +
        (∫ s in Ioc (0:ℝ) r, rate (fun b => X b ω) f p s) + I r ω := by
  filter_upwards [h] with ω hw σ t ht
  exact hw.2 _ (le_trans (WithTop.untopA_le_iff
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top _)).ne |>.mpr (min_le_left ..)) ht)

theorem Evolution.increments (h : Evolution P μ X T f p I) :
    ∀ᵐ ω ∂P, ∀ l r : ℝ≥0, l ≤ r → r ≤ T →
      IntegrableOn (rate (fun b => X b ω) f p) (Ioc (l:ℝ) r) ∧
      pair (X r ω) (f r) - pair (X l ω) (f l) =
        (∫ s in Ioc (l:ℝ) r, rate (fun b => X b ω) f p s) + (I r ω - I l ω) := by
  filter_upwards [h] with ω hw l r hl hr
  have ha := hw.1.mono_set (Ioc_subset_Ioc (le_refl _) (show (l:ℝ) ≤ T from hl.trans hr))
  have hb := hw.1.mono_set (Ioc_subset_Ioc l.val_nonneg (show (r:ℝ) ≤ T from hr))
  refine ⟨hb,?_⟩
  rw [hw.2 _ hr,hw.2 _ (hl.trans hr),← Ioc_union_Ioc_eq_Ioc l.val_nonneg
    (show (l:ℝ) ≤ r from hl)]
  erw [setIntegral_union (s := Ioc 0 (l:ℝ)) (t := Ioc (l:ℝ) r)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc ha hb]
  ring

end Unified.K1.Testing
end
end

/- NoisePrefix -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem white_prefix (S : Gaussian.Solution W γ μ X u) (h : StripTest T f p C) (ht : t ≤ T) :
    S.noise T (onTime t f) =ᵐ[P] S.noise t (onTime T f) := by
  have ht' := (h.restrict ht).good
  have he (k : ℕ) : S.part ht' k T = S.part h.good k t := by
    unfold Gaussian.Solution.part integralUpTo
    congr 1
    funext r ω x
    simp only [timeWindow,stopField,integrand,onTime,indicator,mem_Ioc]
    split_ifs <;> simp
  filter_upwards [S.stopCover,ae_all_iff.mpr fun k => S.noise_part ht' k T,
    ae_all_iff.mpr fun k => S.noise_part h.good k t] with ω hw h1 h2
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  rw [h1 k hk.le,h2 k ((WithTop.coe_le_coe.mpr ht).trans hk.le),he k]

open Stable in
theorem jump_prefix (ht : t ≤ T) {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (timeMarkField γ u (onTime T f)) I) :
    Compensated N (timeMarkField γ u (onTime t f)) (fun s ω => I (min t s) ω) := by
  have ha := hi.sub (hi.after t)
  convert ha using 1
  · ext z
    simp only [Pi.sub_apply,timeMarkField,onTime,indicator,futureSet,mem_Ioc,
      mem_ofPred_eq,mem_univ,and_true]
    split_ifs <;> simp <;> grind
  · ext s ω
    simp only [Pi.sub_apply]
    ring

end Unified.K1.Testing
end
end

/- HeatStrip / kernel -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}
variable {b : ℝ}
theorem strip_kernel (ht : (t:ℝ) < b) (x : ℝ) :
    ∃ p C, StripTest t (MildKernel.φ b x) p C := by
  obtain ⟨A,hA,hb⟩ := MildKernel.bounds ht x
  let p : Family := fun s y => -(1/2:ℝ) * spaceDeriv (MildKernel.φ b x) s y
  have dt : ContinuousOn (Function.uncurry p) (strip t) :=
    (continuousOn_const (c := -(1/2:ℝ))).mul (MildKernel.continuousOn_dxx ht x)
  refine ⟨p,A,hA,fun s _ => MildKernel.smooth b x s,fun s hs y =>
    MildKernel.time_deriv (hs.2.trans_lt ht) x y,MildKernel.continuousOn ht x,
    MildKernel.continuousOn_dx ht x,MildKernel.continuousOn_dxx ht x,dt,fun s hs y => ?_⟩
  obtain ⟨h0,h1,h2⟩ := hb s hs y
  refine ⟨h0,h1,h2,?_⟩
  unfold p
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h2

end Unified.K1.Testing
end
end

/- StoppedPRM -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f g p q : Family} {C D : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {a : Stable.Index} {N : Stable.MarkedPRM a P F}

open Stable
variable {σ : Ω → WithTop ℝ≥0}

omit m in
theorem stopRead_coe (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    (stopRead σ t ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) := by
  rw [stopRead,WithTop.untopA_eq_untop ((min_le_left ..).trans_lt
    (WithTop.coe_lt_top _)).ne,WithTop.coe_untop]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem stopRead_time (hσ : IsStoppingTime F σ) (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (stopRead σ T ω : WithTop ℝ≥0)) := by
  simp_rw [stopRead_coe]
  exact (isStoppingTime_const _ _).min hσ

/-- Subtracting the strictly later integral retains the exit atom. -/
theorem jump_until (hσ : IsStoppingTime F σ) {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (timeMarkField γ u (onTime T f)) I) :
    Compensated N ({z : Ω × Stable.Point | z.2.1 ≤ stopRead σ T z.1}.indicator
      (timeMarkField γ u (onTime T f))) (fun r ω => I (min (stopRead σ T ω) r) ω) := by
  have ha := hi.sub (hi.after_stop (stopRead_time hσ T))
  convert ha using 1
  · ext z
    by_cases hz : z.2.1 ≤ stopRead σ T z.1
    · simp [later,hz,not_lt.mpr hz]
    · simp [later,hz,lt_of_not_ge hz]
  · ext s ω
    simp only [Pi.sub_apply]
    ring


end Unified.K1.Testing
end
end

/- StoppedIncrements -/
section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t : ℝ≥0} {f p q : Family} {C D : ℝ}

open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {I : ℝ≥0 → Ω → ℝ}
    {ι : Type*} {U V : ι → Family}

omit m in
theorem read_mono {l r : ℝ≥0} (hl : l ≤ r) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stopRead σ l ω ≤ stopRead σ r ω := by
  rw [← WithTop.coe_le_coe (α := ℝ≥0),stopRead_coe,stopRead_coe]
  exact min_le_min_right _ (WithTop.coe_le_coe.mpr hl)

omit m in
theorem read_cap (hσ : ∀ ω, σ ω ≤ T) (t : ℝ≥0) (ω : Ω) : stopRead σ t ω ≤ T := by
  rw [← WithTop.coe_le_coe (α := ℝ≥0),stopRead_coe]
  exact (min_le_right ..).trans (hσ ω)

omit m in
theorem read_zero {ω : Ω} (hσ : σ ω = ⊥) (t : ℝ≥0) : stopRead σ t ω = 0 := by
  apply WithTop.coe_injective
  rw [stopRead_coe,hσ,min_eq_right bot_le]
  rfl


end Unified.K1.Testing
end
end

/- OpenPole -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

def poleTest (t : ℝ≥0) (x : ℝ) (T : ℝ≥0) := onTime T (MildKernel.φ t x)

def PoleRead (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (t : ℝ≥0) (x : ℝ)
    (I : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) : Prop :=
  HeatStart.evolve (X s ω) ((t:ℝ)-s) x = HeatStart.evolve μ t x + I s ω

def OpenPole (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (t : ℝ≥0) (x : ℝ)
    (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ s < t, PoleRead μ X t x I ω s

theorem strip_pole_read {p : Family} {C : ℝ} (ht : T < t)
    (h : StripTest T (MildKernel.φ t x) p C)
    (e : Evolution P μ X T (MildKernel.φ t x) p I) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, PoleRead μ X t x I ω s := by
  filter_upwards [e] with ω he s hs
  have hz : ∫ r in Ioc (0:ℝ) s, rate (fun b => X b ω) (MildKernel.φ t x) p r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hp : p r = fun y => -(1/2:ℝ) * spaceDeriv (MildKernel.φ t x) r y :=
      funext fun y => (h.time r ⟨hr.1.le,hr.2.trans hs⟩ y).unique
        (MildKernel.time_deriv (hr.2.trans_lt (NNReal.coe_lt_coe.mpr (hs.trans_lt ht))) x y)
    rw [rate,hp,Gaussian.pair,Gaussian.pair,integral_const_mul]
    ring
  have eq := he.2 s hs
  rw [hz,add_zero] at eq
  simpa only [PoleRead,HeatStart.evolve,Gaussian.pair,MildKernel.φ,sub_zero] using eq

theorem early_windows (ht : 0 < t) :
    ∃ b : ℕ → ℝ≥0, (∀ n, b n < t) ∧ ∀ s < t, ∃ n, s ≤ b n := by
  refine ⟨fun n => if denseSeq ℝ≥0 n < t then denseSeq ℝ≥0 n else 0,fun n => ?_,?_⟩
  · dsimp only; split <;> assumption
  · intro s hs
    obtain ⟨_,⟨n,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between hs
    exact ⟨n,by simpa only [ite_eq_left hu] using hl.le⟩

theorem patch_poles (ht : 0 < t)
    (h : ∀ T < t, ∃ I, Adapted F I ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, PoleRead μ X t x I ω s) :
    ∃ J, Adapted F J ∧ OpenPole P μ X t x J := by
  obtain ⟨b,hb,hc⟩ := early_windows ht
  choose L ha he using fun n => h _ (hb n)
  let k (s : ℝ≥0) := if hs : s < t then (hc s hs).choose else 0
  let J := fun s => L (k s) s
  refine ⟨J,fun s => ha (k s) s,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw s hs
  exact hw (k s) s (by rw [show k s = _ from dite_eq_left hs]; exact (hc s hs).choose_spec)

theorem OpenPole.agree (h : OpenPole P μ X t x J) (ht : T < t)
    (he : ∀ᵐ ω ∂P, ∀ s ≤ T, PoleRead μ X t x I ω s) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, J s ω = I s ω := by
  filter_upwards [h,he] with ω hj hi s hs
  exact add_left_cancel ((hj s (hs.trans_lt ht)).symm.trans (hi s hs))

theorem OpenPole.unique (h : OpenPole P μ X t x J) (k : OpenPole P μ X t x I) :
    ∀ᵐ ω ∂P, ∀ s < t, J s ω = I s ω := by
  filter_upwards [h,k] with ω hj hi s hs
  exact add_left_cancel ((hj s hs).symm.trans (hi s hs))

theorem OpenPole.at_stop (h : OpenPole P μ X t x J) (ht : 0 < t)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = μ) :
    ∀ᵐ ω ∂P, J 0 ω = 0 ∧ ∀ σ : Ω → WithTop ℝ≥0, σ ω < t →
      (∀ r, PoleRead μ X t x J ω (stopRead σ r ω)) ∧
      (stopRead σ t ω : WithTop ℝ≥0) = σ ω ∧
      (σ ω = ⊥ → ∀ r, J (stopRead σ r ω) ω = 0) := by
  filter_upwards [h,h0] with ω hj hx
  have hz : J 0 ω = 0 := by simpa [PoleRead,hx] using (hj 0 ht).symm
  refine ⟨hz,fun σ hσ => ⟨fun r => hj _ ?_,?_,fun he r => by rw [read_zero he,hz]⟩⟩
  · rw [← WithTop.coe_lt_coe (α := ℝ≥0),stopRead_coe]
    exact (min_le_right ..).trans_lt hσ
  · rw [stopRead_coe,min_eq_right hσ.le]


end Unified.K1.Testing
end
end

/- PoleWindows -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

theorem pole_measurable (t T : ℝ≥0) (x : ℝ) : Measurable (poleTest t x T) := by
  have he : poleTest t x T = (Prod.fst ⁻¹' Ioc 0 T).indicator
      (fun z : ℝ≥0 × ℝ => MildKernel.φ t x z.1 z.2) := by
    ext z
    by_cases hz : z.1 ∈ Ioc 0 T <;> simp [poleTest,onTime,hz]
  rw [he]
  exact ((MildKernel.measurable t x).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)).indicator
    (measurable_fst measurableSet_Ioc)

theorem pole_good (hT : T < t) (x : ℝ) : Good (poleTest t x T) := by
  obtain ⟨_,_,h⟩ := strip_kernel (NNReal.coe_lt_coe.mpr hT) x
  exact h.good


end Unified.K1.Testing
end
end

/- PoleOps -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

/-- Only the outputs of the fixed-time mild operators are used here.
These fields are shared by Foundation and the bare weak-equation replay. -/
structure WhiteOps (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun r => X r ω)
  predictable : Paths.PredictableField F.predictable u
  operator : ∀ T : ℝ≥0, ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
    ∃ (hp : PredictableField F (Gaussian.integrand γ u f)) (hl : LocallySquareIntegrable P (Gaussian.integrand γ u f)),
      J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hp hl T ω

open Stable in
structure JumpOps (N : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun r => X r ω)
  predictable : Paths.PredictableField F.predictable u
  operator : ∀ T : ℝ≥0, ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
    ∃ I, Compensated N (timeMarkField γ u f) I ∧ J f =ᵐ[P] I T

theorem white_ops (S : Gaussian.Solution W γ μ X u) : WhiteOps W γ μ X u :=
  ⟨S.paths.initial,S.paths.cadlag,S.paths.predictable,S.operator⟩

theorem jump_ops (S : Stable.LocalSolution N γ μ X u) : JumpOps N γ μ X u :=
  ⟨S.paths.initial,S.paths.cadlag,S.paths.predictable,S.operator⟩

theorem WhiteOps.testLocal (S : WhiteOps W γ μ X u) {f : Mild.Test} (hf : Good f) :
    LocallySquareIntegrable P (Gaussian.integrand γ u f) := by
  obtain ⟨_,_,he⟩ := S.operator 0
  obtain ⟨_,hl,_⟩ := he f hf
  exact hl

theorem WhiteOps.window (S : WhiteOps W γ μ X u) (hT : T < t) (x : ℝ) :
    let hp := predictable_integrand S.predictable γ (pole_good hT x).1
    let hl := S.testLocal (pole_good hT x)
    ∀ᵐ ω ∂P, ∀ s ≤ T, PoleRead μ X t x
      (fun r ω => Real.sqrt 2 * localIntegral W hp hl r ω) ω s := by
  intro hp hl
  obtain ⟨_,_,h⟩ := strip_kernel (NNReal.coe_lt_coe.mpr hT) x
  refine strip_pole_read hT h (h.evolution S.cadlag S.initial
    (fun ω s => (continuous_const.mul ((localIntegral_spec W hp hl).1.1 ω)).continuousWithinAt) ?_)
  intro s hs
  obtain ⟨J,hJ,hj⟩ := S.operator s
  obtain ⟨p,l,he⟩ := hj _ (h.restrict hs).good
  have eq : Gaussian.integrand γ u (onTime s (MildKernel.φ t x)) =
      stopField (fun _ => (s : WithTop ℝ≥0)) (Gaussian.integrand γ u (poleTest t x T)) := by
    funext r ω y
    simp only [poleTest,stopField,WithTop.coe_le_coe,Gaussian.integrand,onTime,indicator,mem_Ioc]
    split_ifs <;> simp
    grind
  refine ⟨J,hJ,he.trans ?_⟩
  filter_upwards [Shift.stopped_local W hp hl (τ := fun _ => s)
    (isStoppingTime_const _ _) p l eq] with ω hw
  exact congrArg (Real.sqrt 2 * ·) (by simpa only [min_self] using hw s :
    localIntegral W p l s ω = localIntegral W hp hl s ω)

theorem WhiteOps.open_pole (S : WhiteOps W γ μ X u) (ht : 0 < t) (x : ℝ) :
    ∃ J, Adapted F J ∧ OpenPole P μ X t x J := by
  refine patch_poles ht fun T hT => ⟨_,?_,S.window hT x⟩
  intro s
  exact measurable_const.mul (((localIntegral_spec W (predictable_integrand S.predictable γ
    (pole_good hT x).1) (S.testLocal (pole_good hT x))).2.2.1 s).measurable)

open Stable in
theorem JumpOps.window (S : JumpOps N γ μ X u) (hT : T < t) (x : ℝ) :
    ∃ I, Compensated N (timeMarkField γ u (poleTest t x T)) I ∧ Adapted F I ∧
      ∀ᵐ ω ∂P, ∀ s ≤ T, PoleRead μ X t x I ω s := by
  obtain ⟨_,_,h⟩ := strip_kernel (NNReal.coe_lt_coe.mpr hT) x
  obtain ⟨_,_,hk⟩ := S.operator T
  obtain ⟨_,hi,_⟩ := hk _ (pole_good hT x)
  obtain ⟨I,hI,ha,_,hc⟩ := (N.exists_compensated_iff hi.predictable).mpr hi.localCost
  refine ⟨I,hI,ha,strip_pole_read hT h (h.evolution S.cadlag S.initial
    (fun ω => (hc ω).isRightContinuous) ?_)⟩
  intro s hs
  obtain ⟨J,hJ,hj⟩ := S.operator s
  obtain ⟨L,hL,he⟩ := hj _ (h.restrict hs).good
  refine ⟨J,hJ,he.trans ?_⟩
  filter_upwards [hL.unique (jump_prefix hs (f := MildKernel.φ t x) hI)] with ω hw
  simpa only [min_self] using hw s

theorem JumpOps.open_pole (S : JumpOps N γ μ X u) (ht : 0 < t) (x : ℝ) :
    ∃ J, Adapted F J ∧ OpenPole P μ X t x J := by
  refine patch_poles ht fun T hT => ?_
  obtain ⟨I,_,ha,he⟩ := S.window hT x
  exact ⟨I,ha,he⟩

end Unified.K1.Testing
end
end

/- PoleWalsh -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

variable {γ : ℝ} {u : Paths.Field Ω}

def stoppedWhitePole (γ : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ)
    (σ : Ω → WithTop ℝ≥0) :=
  stopField σ (Gaussian.integrand γ u (poleTest t x t))

theorem stoppedWhitePole_pred (hu : Paths.PredictableField F.predictable u)
    (hσ : IsStoppingTime F σ) (γ : ℝ) (t : ℝ≥0) (x : ℝ) :
    PredictableField F (stoppedWhitePole γ u t x σ) :=
  (Gaussian.predictable_integrand hu γ (pole_measurable t t x)).stopField hσ

omit m in
theorem pole_cut (hT : T ≤ t) (x γ : ℝ) (u : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) :
    stopField (fun ω => (stopRead σ t ω : WithTop ℝ≥0))
        (Gaussian.integrand γ u (poleTest t x T)) =
      stopField (fun _ => (T : WithTop ℝ≥0)) (stoppedWhitePole γ u t x σ) := by
  funext r ω y
  simp only [stoppedWhitePole,stopField,stopRead_coe,le_min_iff,WithTop.coe_le_coe,
    Gaussian.integrand,poleTest,onTime,indicator,mem_Ioc]
  split_ifs <;> simp <;> grind

omit m in
theorem pole_cut_path {ω : Ω} (hT : T ≤ t) (he : σ ω ≤ T) (x γ : ℝ)
    (u : Paths.Field Ω) (r : ℝ≥0) (y : ℝ) :
    stoppedWhitePole γ u t x σ r ω y =
      stopField σ (Gaussian.integrand γ u (poleTest t x T)) r ω y := by
  by_cases h : 0 < r ∧ (r : WithTop ℝ≥0) ≤ σ ω
  · have hr := WithTop.coe_le_coe.mp (h.2.trans he)
    simp [stoppedWhitePole,stopField,h,Gaussian.integrand,poleTest,onTime,hr,hr.trans hT]
  · simp only [stoppedWhitePole,stopField,ite_eq_right h]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F}

theorem WhiteOps.stoppedWhitePole_local (S : WhiteOps W γ μ X u)
    (ht : 0 < t) (he : ∀ᵐ ω ∂P, σ ω < t) (x : ℝ) :
    LocallySquareIntegrable P (stoppedWhitePole γ u t x σ) := by
  obtain ⟨b,hb,hc⟩ := early_windows ht
  intro r
  filter_upwards [he,ae_all_iff.mpr fun n =>
    Regular.white_stop_local (S.testLocal (pole_good (hb n) x)) σ r] with ω hs hw
  have eq : (stopRead σ t ω : WithTop ℝ≥0) = σ ω := by rw [stopRead_coe,min_eq_right hs.le]
  obtain ⟨n,hn⟩ := hc (stopRead σ t ω) (WithTop.coe_lt_coe.mp (by rwa [eq]))
  have h : σ ω ≤ b n := eq ▸ WithTop.coe_le_coe.mpr hn
  have hd := hw n
  unfold pathEnergy spatialEnergy at hd ⊢
  simp_rw [pole_cut_path (hb n).le h x γ u]
  exact hd

theorem stoppedWhitePole_local (S : Gaussian.Solution W γ μ X u)
    (ht : 0 < t) (he : ∀ᵐ ω ∂P, σ ω < t) (x : ℝ) :
    LocallySquareIntegrable P (stoppedWhitePole γ u t x σ) :=
  WhiteOps.stoppedWhitePole_local (white_ops S) ht he x

end Unified.K1.Testing
end
end

/- PoleCover -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

/-- No deterministic gap between the stop and the pole is assumed. -/
theorem stop_cover (ht : 0 < t) (he : ∀ᵐ ω ∂P, σ ω < t)
    (hf : ∀ᵐ ω ∂P, ∀ r, I r ω = I (min r (stopRead σ t ω)) ω)
    (hw : ∀ T < t, ∀ᵐ ω ∂P, ∀ s ≤ T, I s ω = J (stopRead σ s ω) ω) :
    ∀ᵐ ω ∂P, ∀ r, I r ω = J (stopRead σ r ω) ω := by
  obtain ⟨b,hb,hc⟩ := early_windows ht
  filter_upwards [he,hf,ae_all_iff.mpr fun n => hw _ (hb n)] with ω h ha hq r
  have hm : (stopRead σ t ω : WithTop ℝ≥0) = σ ω := by
    rw [stopRead_coe,min_eq_right h.le]
  obtain ⟨n,hn⟩ := hc (stopRead σ t ω) (WithTop.coe_lt_coe.mp (by rwa [hm]))
  have eq : stopRead σ (min r (stopRead σ t ω)) ω = stopRead σ r ω := by
    apply WithTop.coe_injective
    rw [stopRead_coe,stopRead_coe,WithTop.coe_min,hm,min_assoc,min_self]
  exact (ha r).trans ((hq n _ ((min_le_right ..).trans hn)).trans
    (congrArg (fun z => J z ω) eq))

omit m in
theorem read_within (σ : Ω → WithTop ℝ≥0) (ω : Ω) (hs : s ≤ T) (hT : T ≤ t) :
    min s (stopRead σ t ω) = stopRead σ s ω ∧ stopRead σ s ω ≤ T := by
  constructor
  · apply WithTop.coe_injective
    rw [WithTop.coe_min,stopRead_coe,stopRead_coe,← min_assoc,
      min_eq_left (WithTop.coe_le_coe.mpr (hs.trans hT))]
  · rw [← WithTop.coe_le_coe (α := ℝ≥0),stopRead_coe]
    exact (min_le_left ..).trans (WithTop.coe_le_coe.mpr hs)

end Unified.K1.Testing
end
end

/- WhitePoleStop -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}


theorem WhiteOps.white_cut_agree (S : WhiteOps W γ μ X u) (hσ : IsStoppingTime F σ)
    (h : OpenPole P μ X t x J)
    (L : LocallySquareIntegrable P (stoppedWhitePole γ u t x σ)) (hT : T < t) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, Real.sqrt 2 * localIntegral W
      (stoppedWhitePole_pred S.predictable hσ γ t x) L s ω = J (stopRead σ s ω) ω := by
  let hp := stoppedWhitePole_pred S.predictable hσ γ t x
  have hc : IsStoppingTime F (fun _ => (T : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have hi := Regular.white_stop_local L (fun _ => (T : WithTop ℝ≥0))
  have ha := Shift.stopped_local W hp L (τ := fun _ => T) hc
    (hp.stopField hc) hi rfl
  have hb := Shift.stopped_local W
    (predictable_integrand S.predictable γ (pole_good hT x).1)
    (S.testLocal (pole_good hT x)) (stopRead_time hσ t) (hp.stopField hc) hi
    (pole_cut hT.le x γ u σ).symm
  filter_upwards [ha,hb,h.agree hT (S.window hT x)] with ω h1 h2 h3 s hs
  obtain ⟨hm,hl⟩ := read_within σ ω hs hT.le
  have e := (h1 s).symm.trans (h2 s)
  rw [min_eq_left hs,hm] at e
  exact (congrArg (Real.sqrt 2 * ·) e).trans (h3 _ hl).symm

theorem WhiteOps.white_pole_stopped (S : WhiteOps W γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J) :
    let hp := stoppedWhitePole_pred S.predictable hσ γ t x
    let L := WhiteOps.stoppedWhitePole_local S ht he x
    ∀ᵐ ω ∂P, ∀ r, Real.sqrt 2 * localIntegral W hp L r ω = J (stopRead σ r ω) ω := by
  intro hp L
  refine stop_cover ht he ?_ (fun _ hT => WhiteOps.white_cut_agree S hσ h L hT)
  have e : stoppedWhitePole γ u t x σ =
      stopField (fun ω => (stopRead σ t ω : WithTop ℝ≥0)) (stoppedWhitePole γ u t x σ) := by
    funext r ω y
    simp only [stoppedWhitePole,stopField,stopRead_coe,le_min_iff,WithTop.coe_le_coe,
      Gaussian.integrand,poleTest,onTime,indicator,mem_Ioc]
    split_ifs <;> simp
    grind
  filter_upwards [Shift.stopped_local W hp L (stopRead_time hσ t) hp L e] with ω hw r
  exact congrArg (Real.sqrt 2 * ·) (hw r)

theorem white_cut_agree (S : Gaussian.Solution W γ μ X u) (hσ : IsStoppingTime F σ)
    (h : OpenPole P μ X t x J)
    (L : LocallySquareIntegrable P (stoppedWhitePole γ u t x σ)) (hT : T < t) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, Real.sqrt 2 * localIntegral W
      (stoppedWhitePole_pred S.paths.predictable hσ γ t x) L s ω = J (stopRead σ s ω) ω :=
  WhiteOps.white_cut_agree (white_ops S) hσ h L hT

theorem white_pole_stopped (S : Gaussian.Solution W γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J) :
    let hp := stoppedWhitePole_pred S.paths.predictable hσ γ t x
    let L := stoppedWhitePole_local S ht he x
    ∀ᵐ ω ∂P, ∀ r, Real.sqrt 2 * localIntegral W hp L r ω = J (stopRead σ r ω) ω :=
  WhiteOps.white_pole_stopped (white_ops S) ht hσ he h

end Unified.K1.Testing
end
end

/- PoleJump -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

open Stable
variable {γ : ℝ} {u : Paths.Field Ω}

def stoppedJumpPole (γ : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ)
    (σ : Ω → WithTop ℝ≥0) :=
  {z : Ω × Stable.Point | z.2.1 ≤ stopRead σ t z.1}.indicator
    (timeMarkField γ u (poleTest t x t))

theorem stoppedJumpPole_pred (hu : Paths.PredictableField F.predictable u)
    (hσ : IsStoppingTime F σ) (γ : ℝ) (t : ℝ≥0) (x : ℝ) :
    MarkedPredictable F (stoppedJumpPole γ u t x σ) := by
  let g := timeMarkField γ u (poleTest t x t)
  have hp : MarkedPredictable F g := timeMarkField_predictable hu γ (pole_measurable t t x)
  have eq : stoppedJumpPole γ u t x σ = g - (later (stopRead σ t)).indicator g := by
    funext z
    by_cases h : z.2.1 ≤ stopRead σ t z.1
    · simp [stoppedJumpPole,g,later,h,not_lt.mpr h]
    · simp [stoppedJumpPole,g,later,h,lt_of_not_ge h]
  rw [eq]
  exact Measurable.sub hp (hp.later_part (stopRead_time hσ t))

omit m in
theorem jump_pole_cut (hT : T ≤ t) (x γ : ℝ) (u : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) :
    stoppedJumpPole γ u t x σ - (futureSet T univ).indicator (stoppedJumpPole γ u t x σ) =
      {z : Ω × Stable.Point | z.2.1 ≤ stopRead σ T z.1}.indicator
        (timeMarkField γ u (poleTest t x T)) := by
  funext z
  have eq : z.2.1 ≤ stopRead σ T z.1 ↔ z.2.1 ≤ T ∧ z.2.1 ≤ stopRead σ t z.1 := by
    simp only [← WithTop.coe_le_coe (α := ℝ≥0),stopRead_coe,le_min_iff]
    exact ⟨fun h => ⟨h.1,h.1.trans (WithTop.coe_le_coe.mpr hT),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  simp only [Pi.sub_apply,stoppedJumpPole,indicator,mem_ofPred_eq,eq,
    timeMarkField,poleTest,onTime,mem_Ioc,futureSet,mem_univ,and_true]
  split_ifs <;> simp <;> grind

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem JumpOps.stoppedJumpPole_local (S : JumpOps N γ μ X u)
    (ht : 0 < t) (he : ∀ᵐ ω ∂P, σ ω < t) (x : ℝ) :
    LocalCost a P (stoppedJumpPole γ u t x σ) := by
  obtain ⟨b,hb,hc⟩ := early_windows ht
  have hcst (n : ℕ) : LocalCost a P (timeMarkField γ u (poleTest t x (b n))) := by
    obtain ⟨_,hi,_⟩ := S.window (hb n) x
    exact hi.localCost
  intro r
  filter_upwards [he,ae_all_iff.mpr fun n => hcst n r] with ω hs hw
  have eq : (stopRead σ t ω : WithTop ℝ≥0) = σ ω := by rw [stopRead_coe,min_eq_right hs.le]
  obtain ⟨n,hn⟩ := hc (stopRead σ t ω) (WithTop.coe_lt_coe.mp (by rwa [eq]))
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hw n)
  by_cases hz : z.1 ≤ stopRead σ t ω
  · have hr := hz.trans hn
    simp [stoppedJumpPole,hz,timeMarkField,poleTest,onTime,indicator,mem_Ioc,hr,hr.trans (hb n).le]
  · simp [stoppedJumpPole,hz]

theorem stoppedJumpPole_local (S : LocalSolution N γ μ X u)
    (ht : 0 < t) (he : ∀ᵐ ω ∂P, σ ω < t) (x : ℝ) :
    LocalCost a P (stoppedJumpPole γ u t x σ) :=
  JumpOps.stoppedJumpPole_local (jump_ops S) ht he x

end Unified.K1.Testing
end
end

/- JumpPoleStop -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

open Stable

theorem JumpOps.jump_cut_agree (S : JumpOps N γ μ X u) (hσ : IsStoppingTime F σ)
    (h : OpenPole P μ X t x J)
    (hi : Compensated N (stoppedJumpPole γ u t x σ) I) (hT : T < t) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, I s ω = J (stopRead σ s ω) ω := by
  obtain ⟨L,hl,_,he⟩ := S.window hT x
  have ha := hi.sub (hi.after T)
  rw [jump_pole_cut hT.le x γ u σ] at ha
  have hb := jump_until hσ (f := MildKernel.φ t x) (T := T) hl
  filter_upwards [ha.unique hb,h.agree hT he] with ω hw hj s hs
  have hh := hw s
  obtain ⟨hm,hr⟩ := read_within σ ω hs (le_refl T)
  simp only [Pi.sub_apply,min_eq_right hs,sub_self,sub_zero,min_comm (stopRead σ T ω) s,hm] at hh
  exact hh.trans (hj _ hr).symm

theorem JumpOps.jump_pole_agree (S : JumpOps N γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J)
    (hi : Compensated N (stoppedJumpPole γ u t x σ) I) :
    ∀ᵐ ω ∂P, ∀ r, I r ω = J (stopRead σ r ω) ω := by
  refine stop_cover ht he ?_ (fun _ hT => JumpOps.jump_cut_agree S hσ h hi hT)
  have ha := hi.sub (hi.after_stop (stopRead_time hσ t))
  have eq : stoppedJumpPole γ u t x σ - (later (stopRead σ t)).indicator
      (stoppedJumpPole γ u t x σ) = stoppedJumpPole γ u t x σ := by
    funext z
    by_cases hz : z.2.1 ≤ stopRead σ t z.1
    · simp [later,not_lt.mpr hz]
    · simp [stoppedJumpPole,later,hz]
  rw [eq] at ha
  filter_upwards [hi.unique ha] with ω hw r
  simpa [min_comm r] using hw r

theorem JumpOps.jump_pole_stopped (S : JumpOps N γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J) :
    Compensated N (stoppedJumpPole γ u t x σ) (stoppedProcess J σ) := by
  have hp := stoppedJumpPole_pred S.predictable hσ γ t x
  have hl := JumpOps.stoppedJumpPole_local S ht he x
  obtain ⟨I,hi,_⟩ := (N.exists_compensated_iff hp).mpr hl
  exact (hi.isIntegral.congr_path (JumpOps.jump_pole_agree S ht hσ he h hi)).compensated hp hl

theorem jump_cut_agree (S : LocalSolution N γ μ X u) (hσ : IsStoppingTime F σ)
    (h : OpenPole P μ X t x J)
    (hi : Compensated N (stoppedJumpPole γ u t x σ) I) (hT : T < t) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, I s ω = J (stopRead σ s ω) ω :=
  JumpOps.jump_cut_agree (jump_ops S) hσ h hi hT

theorem jump_pole_agree (S : LocalSolution N γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J)
    (hi : Compensated N (stoppedJumpPole γ u t x σ) I) :
    ∀ᵐ ω ∂P, ∀ r, I r ω = J (stopRead σ r ω) ω :=
  JumpOps.jump_pole_agree (jump_ops S) ht hσ he h hi

theorem jump_pole_stopped (S : LocalSolution N γ μ X u) (ht : 0 < t)
    (hσ : IsStoppingTime F σ) (he : ∀ᵐ ω ∂P, σ ω < t) (h : OpenPole P μ X t x J) :
    Compensated N (stoppedJumpPole γ u t x σ) (stoppedProcess J σ) :=
  JumpOps.jump_pole_stopped (jump_ops S) ht hσ he h

end Unified.K1.Testing
end
end

/- PoleClock -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

def scalarClock (u : Paths.Field Ω) (α γ : ℝ) (t : ℝ≥0) (x : ℝ)
    (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ p : ℝ × ℝ, ‖MildKernel.φ t x p.1 p.2 * (u p.1.toNNReal ω p.2 : ℝ)^γ‖ₑ ^ α
    ∂spaceTime T

theorem scalarClock_bound {u : Paths.Field Ω} {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (α*γ) ω p ∂spaceTime T) < ∞)
    (t : ℝ≥0) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ T < t, scalarClock u α γ t x T ω < ∞ := by
  filter_upwards [hc] with ω hw T hT
  obtain ⟨C,_,hC⟩ := MildKernel.bounds (NNReal.coe_lt_coe.mpr hT) x
  have hB := ENNReal.rpow_lt_top_of_nonneg hα (ENNReal.ofReal_ne_top (r := C))
  have hf := ENNReal.mul_lt_top hB (hw T)
  rw [← lintegral_const_mul' _ _ hB.ne] at hf
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  have hs : ∀ᵐ p : ℝ × ℝ ∂spaceTime T, p.1 ∈ Ioc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with p hp
  simp only [power,Real.eNorm_eq_ofReal_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hγ,
    ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.rpow_mul,mul_comm γ α]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (hC _ (Ioc_subset_Icc_self hp) p.2).1) hα) zero_le

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem white_clock_open (S : Gaussian.Solution W γ μ X u) (t : ℝ≥0) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ T < t, scalarClock u 2 γ t x T ω < ∞ :=
  scalarClock_bound (by norm_num) (le_trans (by norm_num) S.admissible.1) S.global_clock t x

theorem jump_clock_open (S : Stable.LocalSolution N γ μ X u) (t : ℝ≥0) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ T < t, scalarClock u a.val γ t x T ω < ∞ :=
  scalarClock_bound (zero_lt_one.trans a.property.1).le
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1) S.global_clock t x

end Unified.K1.Testing
end
end

/- HeatTesting -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

/-- Values on [0,t). No condition is imposed on the extension at t. -/
def PolePath (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (t : ℝ≥0) (x : ℝ) (J : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, J 0 ω = 0 ∧ (∀ s < t, HeatStart.evolve (X s ω) ((t:ℝ)-s) x =
    HeatStart.evolve μ t x + J s ω) ∧
    ∀ σ : Ω → WithTop ℝ≥0, σ ω < t →
      (stopRead σ t ω : WithTop ℝ≥0) = σ ω ∧
      (∀ r, let v := stopRead σ r ω
            HeatStart.evolve (X v ω) ((t:ℝ)-v) x =
              HeatStart.evolve μ t x + stoppedProcess J σ r ω) ∧
      (σ ω = ⊥ → ∀ r, stoppedProcess J σ r ω = 0)

theorem OpenPole.path (h : OpenPole P μ X t x J) (ht : 0 < t) (h0 : ∀ᵐ ω ∂P, X 0 ω = μ) :
    PolePath P μ X t x J := by
  filter_upwards [h,h.at_stop ht h0] with ω he hs
  refine ⟨hs.1,he,fun σ hw => ?_⟩
  obtain ⟨hr,hv,hz⟩ := hs.2 σ hw
  exact ⟨hv,hr,hz⟩

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

def WhitePoleLaw (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ T < t, scalarClock u 2 γ t x T ω < ∞) ∧
  ∃ J, Adapted F J ∧ PolePath P μ X t x J ∧
    ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime F σ → (∀ᵐ ω ∂P, σ ω < t) →
      ∃ (hp : PredictableField F (stoppedWhitePole γ u t x σ))
        (hl : LocallySquareIntegrable P (stoppedWhitePole γ u t x σ)),
        ∀ᵐ ω ∂P, Continuous (fun r => stoppedProcess J σ r ω) ∧
          ∀ r, stoppedProcess J σ r ω = Real.sqrt 2 * localIntegral W hp hl r ω

open Stable in
def JumpPoleLaw (N : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ T < t, scalarClock u a.val γ t x T ω < ∞) ∧
  ∃ J, Adapted F J ∧ PolePath P μ X t x J ∧
    ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime F σ → (∀ᵐ ω ∂P, σ ω < t) →
      Compensated N (stoppedJumpPole γ u t x σ) (stoppedProcess J σ) ∧
      ∀ᵐ ω ∂P, IsCadlag (fun r => stoppedProcess J σ r ω)

theorem WhiteOps.heat_testing (S : WhiteOps W γ μ X u) (ht : 0 < t) (x : ℝ)
    (hc : ∀ᵐ ω ∂P, ∀ T < t, scalarClock u 2 γ t x T ω < ∞) :
    WhitePoleLaw W γ μ X u t x := by
  obtain ⟨J,ha,h⟩ := S.open_pole ht x
  refine ⟨hc,J,ha,h.path ht S.initial,?_⟩
  intro σ hσ he
  let hp := stoppedWhitePole_pred S.predictable hσ γ t x
  let hl := S.stoppedWhitePole_local ht he x
  refine ⟨hp,hl,?_⟩
  filter_upwards [S.white_pole_stopped ht hσ he h] with ω hw
  have eq : (fun r => stoppedProcess J σ r ω) =
      fun r => Real.sqrt 2 * localIntegral W hp hl r ω := funext fun r => (hw r).symm
  refine ⟨?_,fun r => (hw r).symm⟩
  rw [eq]
  exact continuous_const.mul ((localIntegral_spec W hp hl).1.1 ω)

theorem JumpOps.heat_testing (S : JumpOps N γ μ X u) (ht : 0 < t) (x : ℝ)
    (hc : ∀ᵐ ω ∂P, ∀ T < t, scalarClock u a.val γ t x T ω < ∞) :
    JumpPoleLaw N γ μ X u t x := by
  obtain ⟨J,ha,h⟩ := S.open_pole ht x
  refine ⟨hc,J,ha,h.path ht S.initial,?_⟩
  intro σ hσ he
  have hi := S.jump_pole_stopped ht hσ he h
  refine ⟨hi,?_⟩
  filter_upwards [hi.isIntegral.unique (N.integral_spec hi.localCost hi.predictable)] with ω hw
  rw [funext hw]
  exact N.integral_cadlag hi.localCost hi.predictable ω

theorem white_heat_testing (S : Gaussian.Solution W γ μ X u) (ht : 0 < t) (x : ℝ) :
    WhitePoleLaw W γ μ X u t x :=
  (white_ops S).heat_testing ht x (white_clock_open S t x)

theorem jump_heat_testing (S : Stable.LocalSolution N γ μ X u) (ht : 0 < t) (x : ℝ) :
    JumpPoleLaw N γ μ X u t x :=
  (jump_ops S).heat_testing ht x (jump_clock_open S t x)

end Unified.K1.Testing
end
end

/- JointWeakPole -/
section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Testing
open Mild Gaussian Clock
variable {T t s : ℝ≥0} {x : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {τ : Ω → ℝ≥0}
    {F : Filtration ℝ≥0 m} {I J : ℝ≥0 → Ω → ℝ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem weak_white_pole_ops (S : Gaussian.WeakSolution W γ μ X u) :
    WhiteOps W γ μ X u :=
  ⟨S.paths.initial,S.paths.cadlag,S.paths.predictable,S.operator⟩

theorem weak_jump_pole_ops (S : Stable.LocalWeakSolution N γ μ X u) :
    JumpOps N γ μ X u :=
  ⟨S.paths.initial,S.paths.cadlag,S.paths.predictable,S.operator⟩

theorem weak_white_heat_testing (S : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (x : ℝ) : WhitePoleLaw W γ μ X u t x :=
  (weak_white_pole_ops S).heat_testing ht x
    (scalarClock_bound (by norm_num) (le_trans (by norm_num) S.admissible.1) S.global_clock t x)

theorem weak_jump_heat_testing (S : Stable.LocalWeakSolution N γ μ X u)
    (ht : 0 < t) (x : ℝ) : JumpPoleLaw N γ μ X u t x :=
  (weak_jump_pole_ops S).heat_testing ht x
    (scalarClock_bound (zero_lt_one.trans a.property.1).le
      ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1)
      S.global_clock t x)

end Unified.K1.Testing
end
end

/- 05 / weak Walsh -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Gauss
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω}

/-- The same M gives both the stopped elementary approximation and the L²
density formula of the weak solution, with the original Hilbert heat kernel. -/
theorem weak_walsh_elementary_mild (h : Gaussian.WeakSolution W γ μ X u) (T : ℝ≥0)
    (_hT : 0 < T) :
    ∃ M : ℝ≥0 → Ω → Conv.Space,
      Tail.Walsh W Conv.basis (Conv.integrand_pred h.paths.predictable T γ)
        (Conv.weak_gaussian_clock h T) M ∧
      HeatGrid.Limit W Conv.basis T (Conv.integrand T γ u) M ∧
      ∀ᵐ ω ∂P, Conv.Represents T μ u M ω := by
  obtain ⟨M,j,hm⟩ := Conv.weak_gaussian_mild h T
  exact ⟨M,j,(heat_walsh_elementary_limit j).1,hm⟩

end Unified.K1.Gauss
end
end

/- 09 / weak jump -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Rect
open K1.Poisson.HeatJump Tail Stable
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Countable ι] {b : HilbertBasis ι ℝ E}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}
open scoped Unified.Conv

/-- For each fixed horizon one common full set carries the original mild
representation and terminal convergence of a subsequence of elementary sums. -/
theorem weak_jump_elementary_mild {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : Stable.LocalWeakSolution D γ μ X u) (T : ℝ≥0) :
    ∃ M, Resolution Conv.basis D (Conv.integrand T γ u) T M ∧
      ∃ (K : ℕ → ℝ≥0 → Ω → ℝ → Conv.Space) (V : ℕ → ℝ≥0 → Ω → Conv.Space),
        (∀ n, SumOn D T (K n) (V n)) ∧ Ucp P T V M ∧
        ∀ᵐ ω ∂P, Conv.Represents T μ u M ω ∧
          Tendsto (fun n => V n T ω) atTop (𝓝 (M T ω)) := by
  obtain ⟨M,j,rep⟩ := Conv.weak_stable_mild h T
  have r := heat_jump_elementary_limit (Conv.integrand_pred h.paths.predictable T γ)
    (Conv.weak_stable_clock h T) j
  obtain ⟨K,V,hv,_,lim⟩ := r.unstopped
  obtain ⟨l,hl,he⟩ := subsequence lim
  refine ⟨M,r,K ∘ l,V ∘ l,fun n => hv _,fun ε hp => (lim ε hp).comp hl.tendsto_atTop,?_⟩
  filter_upwards [rep,he] with ω hr hs
  exact ⟨hr,hs T le_rfl⟩

end Unified.K1.Rect
end
end

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
noncomputable section
namespace Unified.K1.Testing
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {T t : ℝ≥0} {x : ℝ} {J : ℝ≥0 → Ω → ℝ}

/-- A single process on the open interval, extended constantly from each compact endpoint. -/
def capRead (J : ℝ≥0 → Ω → ℝ) (T r : ℝ≥0) (ω : Ω) := J (min T r) ω

omit m in
theorem cap_const (J : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    stoppedProcess J (fun _ => (T : WithTop ℝ≥0)) = capRead J T := by
  funext r ω
  simp only [stoppedProcess, ← WithTop.coe_min, min_comm r T]
  rfl

omit m in
theorem cap_overlap (J : ℝ≥0 → Ω → ℝ) (S T r : ℝ≥0) (ω : Ω)
    (hs : r ≤ S) (ht : r ≤ T) : capRead J S r ω = capRead J T r ω := by
  simp [capRead,min_eq_right hs,min_eq_right ht]

theorem cap_adapted (ha : Adapted F J) (T : ℝ≥0) : Adapted F (capRead J T) :=
  fun r => (ha (min T r)).mono (F.mono (min_le_right ..)) le_rfl

/-- A single exceptional set suffices, by countable exhaustion.
This yields genuine paths for all samples, as required by Walsh and Jump. -/
theorem regular_version [F.IsComplete P] (ht : 0 < t) (ha : Adapted F J)
    (R : (ℝ≥0 → ℝ) → Prop) (hz : R (fun _ => 0))
    (hm : ∀ f, R f → ∀ b, R (fun r => f (min b r)))
    (hr : ∀ T < t, ∀ᵐ ω ∂P, R (fun r => capRead J T r ω)) :
    ∃ L, Adapted F L ∧ (∀ᵐ ω ∂P, ∀ s, L s ω = J s ω) ∧
      ∀ T < t, ∀ ω, R (fun r => capRead L T r ω) := by
  classical
  obtain ⟨b,hb,hc⟩ := early_windows ht
  let A := {ω | ∀ n, R (fun r => capRead J (b n) r ω)}
  have hA : ∀ᵐ ω ∂P, ω ∈ A := ae_all_iff.mpr fun n => hr _ (hb n)
  let L := fun s => A.indicator (J s)
  have eq : ∀ᵐ ω ∂P, ∀ s, L s ω = J s ω := by
    filter_upwards [hA] with ω hw s using indicator_of_mem hw _
  refine ⟨L,?_,eq,?_⟩
  · intro s B hB
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (ha s hB)
    filter_upwards [eq] with ω hw using iff_of_eq (congrArg (fun z => z ∈ B) (hw s))
  · intro T hT ω
    by_cases hω : ω ∈ A
    · obtain ⟨n,hn⟩ := hc T hT
      have hv := hm _ (hω n) T
      simpa only [capRead,L,indicator_of_mem hω,← min_assoc,min_eq_right hn] using hv
    · simpa only [capRead,L,indicator_of_notMem hω] using hz

/-- Unwindowed scalar kernel; only deterministic horizons strictly below t are used. -/
def pole (t : ℝ≥0) (x γ : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  heatKernel ((t:ℝ)-s) (x-y) * (u s ω y : ℝ)^γ

theorem pole_pred (hu : Paths.PredictableField F.predictable u) (t : ℝ≥0) (x γ : ℝ) :
    Tail.Pred F (pole t x γ u) := by
  apply Gaussian.predictable_integrand hu γ (φ := fun p => MildKernel.φ t x p.1 p.2)
  exact (MildKernel.measurable t x).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)

theorem pole_clock (hp : Tail.Pred F (pole t x γ u)) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    Tail.clock a 0 T (pole t x γ u) ω = scalarClock u a γ t x T ω := by
  rw [Tail.prod_clock hp]
  simp only [NNReal.coe_zero]
  apply lintegral_congr_ae
  have hs : ∀ᵐ p : ℝ × ℝ ∂Clock.spaceTime T, p.1 ∈ Ioc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with p h
  simp only [pole,MildKernel.φ,Real.coe_toNNReal _ h.1.le]

omit m in
theorem white_window_eq (hT : T < t) (x γ : ℝ) (u : Paths.Field Ω) :
    (fun s ω y => ⟪(1:ℝ), Tail.window 0 T (pole t x γ u) s ω y⟫_ℝ) =
      stoppedWhitePole γ u t x (fun _ => (T : WithTop ℝ≥0)) := by
  funext s ω y
  simp only [Tail.window,stoppedWhitePole,stopField,WithTop.coe_le_coe,
    Gaussian.integrand,poleTest,Mild.onTime,indicator,mem_Ioc,Real.inner_apply,one_mul,
    pole,MildKernel.φ]
  split_ifs <;> simp
  grind

omit m in
theorem jump_window_eq (hT : T < t) (x γ : ℝ) (u : Paths.Field Ω) :
    Stable.markedSlice (fun ω s y => pole t x γ u s ω y) 0 T univ =
      stoppedJumpPole γ u t x (fun _ => (T : WithTop ℝ≥0)) := by
  funext z
  have he : stopRead (fun _ : Ω => (T : WithTop ℝ≥0)) t z.1 = T := by
    apply WithTop.coe_injective
    rw [stopRead_coe,min_eq_right (WithTop.coe_le_coe.mpr hT.le)]
  simp only [Stable.markedSlice,stoppedJumpPole,he,Stable.timeMarkField,poleTest,Mild.onTime,
    indicator,mem_Ioc,mem_inter_iff,mem_univ,mem_preimage,mem_ofPred_eq,pole,MildKernel.φ]
  split_ifs <;> simp <;> grind

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem path_modify {L : ℝ≥0 → Ω → ℝ} (h : PolePath P μ X t x J)
    (he : ∀ᵐ ω ∂P, ∀ s, L s ω = J s ω) : PolePath P μ X t x L := by
  filter_upwards [h,he] with ω hw eq
  simp only [stoppedProcess,eq]
  exact hw

/-- One regular version for all compact windows, with cuts on the real clock. -/
theorem white_compacts (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < t) (x : ℝ) :
    ∃ L, Adapted F L ∧ PolePath P μ X t x L ∧
      (∀ᵐ ω ∂P, ∀ T < t, Tail.clock 2 0 T (pole t x γ u) ω < ∞) ∧
      ∀ T < t, ∃ (hp : Tail.Pred F (pole t x γ u))
        (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole t x γ u) ω ≠ ∞),
        Tail.Walsh W basis hp hf (capRead L T) ∧
        Gauss.HeatGrid.Limit W basis T (pole t x γ u) (capRead L T) := by
  obtain ⟨fin,J,ha,path,law⟩ := weak_white_heat_testing h ht x
  have hp := pole_pred h.paths.predictable t x γ
  have hf : ∀ᵐ ω ∂P, ∀ T < t, Tail.clock 2 0 T (pole t x γ u) ω < ∞ := by
    filter_upwards [fin] with ω hw T hT
    rw [pole_clock hp]
    exact hw T hT
  have spec (T : ℝ≥0) (hT : T < t) :=
    law (fun _ => (T : WithTop ℝ≥0)) (isStoppingTime_const _ _)
      (ae_of_all _ fun _ => WithTop.coe_lt_coe.mpr hT)
  have hc (T : ℝ≥0) (hT : T < t) : ∀ᵐ ω ∂P, Continuous (fun r => capRead J T r ω) := by
    obtain ⟨_,_,e⟩ := spec T hT
    rw [cap_const] at e
    exact e.mono fun _ hw => hw.1
  obtain ⟨L,had,eq,reg⟩ := regular_version ht ha Continuous continuous_const
    (fun _ h b => h.comp (continuous_const.min continuous_id)) hc
  refine ⟨L,had,path_modify path eq,hf,fun T hT => ?_⟩
  have finite : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole t x γ u) ω ≠ ∞ :=
    hf.mono fun _ hw => (hw T hT).ne
  obtain ⟨M,j⟩ := Tail.walsh_exists basis W hp finite
  have test := j.scalarize (1:ℝ)
  rw [white_window_eq hT] at test
  simp only [Real.inner_apply,one_mul] at test
  obtain ⟨_,_,hj⟩ := test
  obtain ⟨_,_,he⟩ := spec T hT
  rw [cap_const] at he
  have hL : Tail.Walsh W basis hp finite (capRead L T) := by
    refine ⟨cap_adapted had T,reg T hT,?_⟩
    filter_upwards [eq,he,hj,j.2.2] with ω hw hJ hM hcoord i s
    have same : capRead L T s ω = M s ω := by
      rw [capRead,hw]
      exact (hJ.2 s).trans (hM s).symm
    rw [same]
    exact hcoord i s
  exact ⟨hp,finite,hL,(Gauss.heat_walsh_elementary_limit hL).1⟩

/-- The cutoff includes the terminal atom. The coordinate count is one. -/
theorem jump_compacts (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < t) (x : ℝ) :
    ∃ L, Adapted F L ∧ PolePath P μ X t x L ∧
      (∀ᵐ ω ∂P, ∀ T < t, Tail.clock α.val 0 T (pole t x γ u) ω < ∞) ∧
      ∀ T < t, Poisson.HeatJump.Resolution basis D (pole t x γ u) T (capRead L T) := by
  obtain ⟨fin,J,ha,path,law⟩ := weak_jump_heat_testing h ht x
  have hp := pole_pred h.paths.predictable t x γ
  have hf : ∀ᵐ ω ∂P, ∀ T < t, Tail.clock α.val 0 T (pole t x γ u) ω < ∞ := by
    filter_upwards [fin] with ω hw T hT
    rw [pole_clock hp]
    exact hw T hT
  have spec (T : ℝ≥0) (hT : T < t) :=
    law (fun _ => (T : WithTop ℝ≥0)) (isStoppingTime_const _ _)
      (ae_of_all _ fun _ => WithTop.coe_lt_coe.mpr hT)
  have hc (T : ℝ≥0) (hT : T < t) : ∀ᵐ ω ∂P, IsCadlag (fun r => capRead J T r ω) := by
    have e := (spec T hT).2
    rwa [cap_const] at e
  obtain ⟨L,had,eq,reg⟩ := regular_version ht ha IsCadlag
    (continuous_const.isCadlag) (fun _ h b => Tail.cadlag_min h b) hc
  refine ⟨L,had,path_modify path eq,hf,fun T hT => ?_⟩
  have hi := (spec T hT).1
  rw [cap_const,← jump_window_eq hT] at hi
  have unit (i : Unit) (z : ℝ) : ⟪basis i,z⟫_ℝ = z := by
    simp only [basis,OrthonormalBasis.coe_toHilbertBasis,OrthonormalBasis.singleton_apply]
    exact mul_one z
  have hL : Tail.Jump basis D (pole t x γ u) 0 T univ (capRead L T) := by
    refine ⟨cap_adapted had T,reg T hT,fun i => ?_⟩
    simp only [Tail.component,unit]
    obtain ⟨f,v,hg,h1,h2,h3,loc,M,h4,h5,h6⟩ := hi
    refine ⟨f,v,hg,h1,h2,h3,loc,M,h4,h5,?_⟩
    filter_upwards [eq,h6] with ω hw hJ s
    rw [capRead,hw]
    exact hJ s
  exact Rect.heat_jump_elementary_limit hp (hf.mono fun _ hw => (hw T hT).ne) hL

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E} {b : HilbertBasis ι ℝ E}

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem control_clock (H : ℝ≥0 → Ω → ℝ → E) (T s : ℝ≥0) (ω : Ω) :
    pathEnergy (Tail.Scalar.control 0 T H) s ω = Tail.clock 2 0 (min s T) H ω := by
  rw [Tail.clock_two,← Tail.energy_window_eq]
  refine lintegral_congr fun v => lintegral_congr fun y => ?_
  simp only [Tail.Scalar.control,timeWindow,Tail.window]
  split <;> simp [eNorm_pow]

open Gauss.HeatGrid in
def WhiteLimits (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) (T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) : Prop :=
  (∃ (hp : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞), Tail.Walsh W b hp hf M) ∧
  Gauss.HeatGrid.Limit W b T H M ∧
  (∀ n, ∃ a : ℕ → Mesh P F ι, (∀ k, Tail.Pred F (input b (a k))) ∧
    Tendsto (fun k => energy P (input b (a k) - layer T H n)) atTop (𝓝 0) ∧
    ∀ r ≤ T, TendstoInMeasure P (fun k => run b W T (a k) r) atTop
      (stoppedProcess M (cut T H n) r)) ∧
  ∃ a : ℕ → Mesh P F ι, (∀ k, Tail.Pred F (input b (a k))) ∧
    Tendsto (fun k => energy P (input b (a k) - layer T H k)) atTop (𝓝 0) ∧
    ∀ r ≤ T, TendstoInMeasure P (fun k => run b W T (a k) r) atTop (M r)

open Gauss.HeatGrid in
theorem white_limits [Countable ι] {p : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    (j : Tail.Walsh W b p hf M) (lim : Gauss.HeatGrid.Limit W b T H M) :
    WhiteLimits W b T H M := by
  refine ⟨⟨p,hf,j⟩,lim,fun n => ?_,?_⟩
  · obtain ⟨a,ha⟩ := lim.grid n
    refine ⟨a,fun k => input_pred b (a k),ha,fun r hr => tendstoInMeasure_iff_eNorm.mpr ?_⟩
    intro ε he hf'
    let R := fun k => gap T (run b W T (a k)) (stoppedProcess M (cut T H n))
    have hlim := ENNReal.Tendsto.mul_const (b := (ε^2)⁻¹) (lim.integral n a ha)
      (Or.inr (ENNReal.inv_ne_top.mpr (pow_ne_zero _ he.ne')))
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro k
    have hb : P {ω | ε ^ 2 ≤ R k ω ^ 2} ≤ (∫⁻ ω, R k ω ^ 2 ∂P) * (ε ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact meas_ge_le_lintegral_div ((maximal j n (a k)).1.pow_const (2:ℕ))
        (pow_ne_zero _ he.ne') (ENNReal.pow_ne_top hf')
    refine (measure_mono ?_).trans hb
    intro ω hw
    change ε ^ 2 ≤ R k ω ^ 2
    apply pow_le_pow_left₀ zero_le _ 2
    exact le_iSup₂_of_le r hr hw
  · obtain ⟨a,ha⟩ := lim.diagonal
    refine ⟨a,fun k => input_pred b (a k),ha,fun r hr => tendstoInMeasure_iff_eNorm.mpr ?_⟩
    intro ε he hf'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lim.probability a ha ε he hf') (fun _ => bot_le) fun k => measure_mono ?_
    intro ω hw
    change ε ≤ gap T (run b W T (a k)) M ω
    exact le_iSup₂_of_le r hr hw

open Poisson.HeatJump in
def JumpLimits (b : HilbertBasis ι ℝ E) (D : Stable.MarkedPRM α P F)
    (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (M : ℝ≥0 → Ω → E) : Prop :=
  Resolution b D H T M ∧
  (∀ n, ∃ K V, Approx D T (cut (level α T H n) H) K V ∧
    (∀ k, Tail.Pred F (K k)) ∧
    ∀ r ≤ T, TendstoInMeasure P (fun k => V k r) atTop (halted (level α T H n) M r)) ∧
  ∃ (K : ℕ → ℝ≥0 → Ω → ℝ → E) (V : ℕ → ℝ≥0 → Ω → E), (∀ k, Tail.Pred F (K k) ∧ SumOn D T (K k) (V k)) ∧
    Tendsto (fun k => budget P α T (cut (level α T H k) H - K k)) atTop (𝓝 0) ∧
    ∀ r ≤ T, TendstoInMeasure P (fun k => V k r) atTop (M r)

open Poisson.HeatJump in
omit [CompleteSpace E] in
theorem jump_limits [Countable ι] (lim : Resolution b D H T M) : JumpLimits b D H T M := by
  have prob {V : ℕ → ℝ≥0 → Ω → E} {N : ℝ≥0 → Ω → E} (h : Ucp P T V N) (r : ℝ≥0)
      (hr : r ≤ T) : TendstoInMeasure P (fun k => V k r) atTop (N r) := by
    apply tendstoInMeasure_iff_norm.mpr
    intro ε he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε/2) (half_pos he)) (fun _ => bot_le) fun k => measure_mono ?_
    intro ω hw
    exact ⟨r,hr,(half_lt_self he).trans_le hw⟩
  refine ⟨lim,fun n => ?_,?_⟩
  · obtain ⟨K,V,h⟩ := lim.layers n
    exact ⟨K,V,h,fun k => simple_pred (simple_jump b (h.1 k)).1,
      prob (lim.canonical n K V h).1⟩
  · obtain ⟨K,V,hs,ha,hu⟩ := lim.unstopped
    exact ⟨K,V,fun k => ⟨simple_pred (simple_jump b (hs k)).1,hs k⟩,ha,prob hu⟩
end

/- The integrand in the space-time Hilbert space, including its open upper endpoint. -/
omit m in
theorem heat_vector (t v : ℝ≥0) (z γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    Conv.integrand t γ u v ω z =ᵐ[volume] fun p : ℝ × ℝ =>
      (if (v:ℝ) < p.1 ∧ p.1 < (t:ℝ) then heatKernel (p.1-v) (p.2-z) else 0) *
        (u v ω z : ℝ)^γ := by
  unfold Conv.integrand
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Conv.atom_ae t v z] with p hp
  simp only [Pi.smul_apply,smul_eq_mul,hp]
  rw [← neg_sub p.2 z,heatKernel_neg,mul_comm]

/-- The same event contains all scalar read times, all compact scalar clocks,
the terminal Hilbert clock and the L² representation on the original sample. -/
def Common (a γ : ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (t : ℝ≥0) (x : ℝ) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space) (ω : Ω) : Prop :=
  J 0 ω = 0 ∧
  (∀ s < t, HeatStart.evolve (X s ω) ((t:ℝ)-s) x = HeatStart.evolve μ t x + J s ω) ∧
  (∀ T < t, Tail.clock a 0 T (pole t x γ u) ω < ∞) ∧
  Tail.clock a 0 t (Conv.integrand t γ u) ω < ∞ ∧
  Conv.Represents t μ u M ω ∧
  MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2
    ((volume : Measure (ℝ × ℝ)).restrict (Prod.fst ⁻¹' Ioo (0:ℝ) (t:ℝ))) ∧
  (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict
    (Prod.fst ⁻¹' Ioo (0:ℝ) (t:ℝ))] fun p => HeatStart.evolve μ p.1 p.2 + (M t ω) p

omit [IsProbabilityMeasure P] in
theorem common_event {a : ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    (hj : PolePath P μ X t x J)
    (hs : ∀ᵐ ω ∂P, ∀ T < t, Tail.clock a 0 T (pole t x γ u) ω < ∞)
    (hh : ∀ᵐ ω ∂P, Tail.clock a 0 t (Conv.integrand t γ u) ω ≠ ∞)
    (hm : ∀ᵐ ω ∂P, Conv.Represents t μ u M ω) :
    ∀ᵐ ω ∂P, Common a γ μ X u t x J M ω := by
  filter_upwards [hj,hs,hh,hm] with ω h1 h2 h3 h4
  refine ⟨h1.1,h1.2.1,h2,lt_top_iff_ne_top.mpr h3,h4,?_,?_⟩
  · refine (h4.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.preimage measurable_fst)] with p h
    apply indicator_of_mem
    exact ⟨h.1,h.2.le⟩
  have e := h4.2.2
  rw [Conv.spaceTime_eq] at e
  exact ae_mono (Measure.restrict_mono (preimage_mono Ioo_subset_Ioc_self) le_rfl) e

/- All Gaussian stopped values on their domains are reads of J.
In particular both the window and the level can be changed on an overlap. -/
open Gauss.HeatGrid in
def WhiteOverlap (J : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) : Prop :=
  ∀ ω, ∀ T < t, ∀ n (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ cut T H n ω →
    stoppedProcess (capRead J T) (cut T H n) s ω = J s ω

open Poisson.HeatJump in
def JumpOverlap (J : ℝ≥0 → Ω → ℝ) (α : Stable.Index) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (t : ℝ≥0) : Prop :=
  ∀ ω, ∀ T < t, ∀ n s, s ≤ level α T H n ω →
    halted (level α T H n) (capRead J T) s ω = J s ω

omit m in
theorem white_overlap (J : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) :
    WhiteOverlap J H t := by
  intro ω T _ n s hs
  have hT : s ≤ T := WithTop.coe_le_coe.mp (hs.trans (min_le_right ..))
  rw [stoppedProcess_eq_of_le hs,capRead,min_eq_right hT]

open Poisson.HeatJump in
omit m in
theorem jump_overlap (J : ℝ≥0 → Ω → ℝ) (α : Stable.Index) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (t : ℝ≥0) : JumpOverlap J α H t := by
  intro ω T _ n s hs
  have hT := hs.trans (level_le α H n ω)
  rw [halted,min_eq_right hs,capRead,min_eq_right hT]

def WhiteConclusion (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∃ J M, Adapted F J ∧ PolePath P μ X t x J ∧
    (∀ T < t, WhiteLimits W basis T (pole t x γ u) (capRead J T)) ∧
    WhiteOverlap J (pole t x γ u) t ∧
    WhiteLimits W Conv.basis t (Conv.integrand t γ u) M ∧
    (∀ᵐ ω ∂P, Common 2 γ μ X u t x J M ω)

def JumpConclusion (D : Stable.MarkedPRM α P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∃ J M, Adapted F J ∧ PolePath P μ X t x J ∧
    (∀ T < t, JumpLimits basis D (pole t x γ u) T (capRead J T)) ∧
    JumpOverlap J α (pole t x γ u) t ∧
    JumpLimits Conv.basis D (Conv.integrand t γ u) t M ∧
    (∀ᵐ ω ∂P, Common α.val γ μ X u t x J M ω)

theorem white_testing (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < t) (x : ℝ) :
    WhiteConclusion W γ μ X u t x := by
  obtain ⟨J,ha,hp,hs,hc⟩ := white_compacts h ht x
  obtain ⟨M,j,lim,hm⟩ := Gauss.weak_walsh_elementary_mild h t ht
  refine ⟨J,M,ha,hp,?_,white_overlap J _ t,white_limits j lim,
    common_event hp hs (Conv.weak_gaussian_clock h t) hm⟩
  intro T hT
  obtain ⟨_,_,w,ws⟩ := hc T hT
  exact white_limits w ws

theorem jump_testing (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < t) (x : ℝ) :
    JumpConclusion D γ μ X u t x := by
  obtain ⟨J,ha,hp,hs,hc⟩ := jump_compacts h ht x
  obtain ⟨M,lim,K,V,_,_,hm⟩ := Rect.weak_jump_elementary_mild h t
  exact ⟨J,M,ha,hp,fun T hT => jump_limits (hc T hT),jump_overlap J α _ t,jump_limits lim,
    common_event hp hs (Conv.weak_stable_clock h t) (hm.mono fun _ hw => hw.1)⟩

end Unified.K1.Testing

namespace Unified.K1
open Testing in
theorem heat_testing {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (γ : ℝ) (μ : FiniteMeasure ℝ) (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    (∀ W : WhiteNoise P F, Unified.Gaussian.WeakSolution W γ μ X u →
      WhiteConclusion W γ μ X u t x) ∧
    (∀ (α : Unified.Stable.Index) (D : Unified.Stable.MarkedPRM α P F),
      Unified.Stable.LocalWeakSolution D γ μ X u → JumpConclusion D γ μ X u t x) :=
  ⟨fun _ h => white_testing h ht x,fun _ _ h => jump_testing h ht x⟩

end Unified.K1
end

