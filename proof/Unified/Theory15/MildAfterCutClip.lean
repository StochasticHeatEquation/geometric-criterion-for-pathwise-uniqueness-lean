import Unified.Theory15.MildAfterCutDriver

/- A time projection in the actual E r T. On test vectors supported
   before l, the scalar integrands vanish after l, including for jumps. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

def early (l : ℝ≥0) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iio (l:ℝ)

theorem early_meas (l : ℝ≥0) : MeasurableSet (early l) :=
  measurableSet_Iio.preimage measurable_fst

def clip (l : ℝ≥0) (x : E r T) : E r T :=
  ((Lp.memLp x).indicator (early_meas l).nullMeasurableSet).toLp _

theorem clip_ae (l : ℝ≥0) (x : E r T) : clip l x =ᵐ[slab r T] (early l).indicator x :=
  ((Lp.memLp x).indicator (early_meas l).nullMeasurableSet).coeFn_toLp

theorem clip_inner (l : ℝ≥0) (x y : E r T) :
    inner ℝ (clip l x) y = inner ℝ x (clip l y) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [clip_ae l x,clip_ae l y] with p hx hy
  rw [hx,hy]
  by_cases hp : p ∈ early l <;> simp [hp]

theorem vanishes {Ω : Type*} {l v : ℝ≥0} (hl : l < v) (x : E r T)
    (b : Paths.Field Ω) (ω : Ω) (z : ℝ) :
    inner ℝ (clip l x) (H r T b v ω z) = 0 := by
  rw [clip_inner]
  suffices he : clip l (H r T b v ω z) = 0 by rw [he,inner_zero_right]
  apply Lp.ext
  filter_upwards [clip_ae l (H r T b v ω z),H_ae r T b v ω z,Lp.coeFn_zero ℝ 2 (slab r T)]
    with p hp he hz
  rw [hp,hz]
  by_cases hs : p ∈ early l
  · have hv := (show p.1 < (l:ℝ) from hs).trans (NNReal.coe_lt_coe.mpr hl)
    rw [indicator_of_mem hs,he,bracket_zero hv.le,zero_mul]
    rfl
  · exact indicator_of_notMem hs _

/-- Only countably many early tests are needed to pass from all rational
    horizons to a simultaneous event at arbitrary, even random, times. -/
theorem exhaust {t : ℝ≥0} {x y : E r T}
    (h : ∀ q : ℚ, (q:ℝ).toNNReal ≤ t → clip (q:ℝ).toNNReal x = clip (q:ℝ).toNNReal y) :
    ∀ᵐ p ∂slab r T, p.1 < (t:ℝ) → x p = y p := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => clip_ae (q:ℝ).toNNReal x),
    ae_all_iff.mpr (fun q : ℚ => clip_ae (q:ℝ).toNNReal y)] with p hx hy ht
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn ht
  have hp : p ∈ early (q:ℝ).toNNReal := hq.trans_le (Real.le_coe_toNNReal _)
  have he := hx q
  rw [h q (Real.toNNReal_le_iff_le_coe.mpr hqt.le),hy q,
    indicator_of_mem hp,indicator_of_mem hp] at he
  exact he.symm

open TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u b : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a} {M : ℝ≥0 → Ω → E r T}

private theorem scalar_const {l : ℝ≥0} {K : ℝ≥0 → Ω → ℝ → ℝ}
    (W : WhiteNoise P F) (hp : PredictableField F K) (hl : LocallySquareIntegrable P K)
    (hz : ∀ s, l < s → ∀ ω y, K s ω y = 0) :
    ∀ᵐ ω ∂P, ∀ t, l ≤ t → localIntegral W hp hl t ω = localIntegral W hp hl l ω := by
  have hs := isStoppingTime_const F l
  have h := Gaussian.after_pred (τ:=fun _ => l) hs hp
  have hc := Gaussian.after_local (fun _ => l) hl
  have he (t : ℝ≥0) : localIntegral W h hc t =ᵐ[P] 0 := by
    apply Tail.local_zero_before
    intro s _ ω y
    unfold Gaussian.after
    split_ifs with hx
    · exact hz s hx ω y
    · rfl
  filter_upwards [Gaussian.local_after (τ:=fun _ => l) W hs hp hl,
      ae_all_iff.mpr fun i => he (denseSeq ℝ≥0 i)] with ω hw ha t ht
  have hu : (fun s => localIntegral W h hc s ω) = fun _ => (0:ℝ) :=
    (denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec W h hc).1.1 ω)
      (continuous_const (y:=(0:ℝ))) (funext ha)
  have hv := hw t
  rw [min_eq_right ht,show localIntegral W h hc t ω = 0 from congrFun hu t] at hv
  exact sub_eq_zero.mp hv.symm

theorem white_const (j : Driven (.white W) r T b M) (l : ℝ≥0) (x : E r T) :
    ∀ᵐ ω ∂P, ∀ t, l ≤ t → inner ℝ (clip l x) (M t ω) = inner ℝ (clip l x) (M l ω) := by
  unfold Driven at j
  obtain ⟨_,_,hj⟩ := j
  obtain ⟨hp,hl,he⟩ := hj.scalarize (clip l x)
  have hc := scalar_const (l:=l) W hp hl (by
    intro s hs ω z
    unfold Tail.window
    split_ifs
    · exact vanishes hs x b ω z
    · exact inner_zero_right _)
  filter_upwards [he,hc] with ω hw hu t ht
  rw [hw t,hw l,hu t ht]

open Stable in
theorem marked_const {c : Scheme δ.val} (q : MarkedEquation D c γ μ X u)
    (j : Driven (.marked D) r T (amplitude c γ u) M) (l : ℝ≥0) (x : E r T) :
    ∀ᵐ ω ∂P, ∀ t, l ≤ t → inner ℝ (clip l x) (M t ω) = inner ℝ (clip l x) (M l ω) := by
  change Tail.Jump (basis r T) D (H r T (amplitude c γ u)) r T univ M at j
  have hj := j.scalarize (pred (amplitude_pred c γ q.choose.predictable) r T)
    MeasurableSet.univ (clock (zero_lt_one.trans δ.property.1) r (Conv.RootPath.stable_clock q T))
      (clip l x)
  have hz : (futureSet l univ).indicator
      (markedSlice (fun ω s y => inner ℝ (clip l x) (H r T (amplitude c γ u) s ω y))
        r T univ) = 0 := by
    funext p
    by_cases hp : p ∈ futureSet l univ
    · rw [indicator_of_mem hp]
      have hs : l < p.2.1 := hp.1
      by_cases hm : p.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T
      · rw [markedSlice,indicator_of_mem hm,vanishes hs,zero_mul]
        rfl
      · exact indicator_of_notMem hm _
    · exact indicator_of_notMem hp _
  have hc := hj.after l
  rw [hz] at hc
  filter_upwards [hc.unique (Compensated.zero D)] with ω hw t ht
  simpa only [min_eq_left ht,Pi.zero_apply,sub_eq_zero] using hw t

theorem clipped (q : d.Equation c γ μ X u) (j : Driven d r T (amplitude c γ u) M)
    (l : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, l ≤ t → clip l (M t ω) = clip l (M l ω) := by
  have he (x : E r T) : ∀ᵐ ω ∂P, ∀ t, l ≤ t →
      inner ℝ (clip l x) (M t ω) = inner ℝ (clip l x) (M l ω) := by
    cases d with
    | white W => exact white_const (W:=W) j l x
    | @marked δ D => exact marked_const (D:=D) (c:=c) q j l x
  filter_upwards [ae_all_iff.mpr fun i => he (basis r T i)] with ω hw t ht
  apply (basis r T).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← clip_inner,← clip_inner,hw i t ht]

theorem causal (q : d.Equation c γ μ X u) (j : Driven d r T (amplitude c γ u) M) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ᵐ p ∂slab r T, p.1 < (t:ℝ) → M t ω p = M T ω p := by
  filter_upwards [ae_all_iff.mpr (fun l : ℚ => clipped q j (l:ℝ).toNNReal)] with ω hw t ht
  exact exhaust (fun l hl => (hw l t hl).trans (hw l T (hl.trans ht)).symm)

end Unified.Theory15.AfterCut
