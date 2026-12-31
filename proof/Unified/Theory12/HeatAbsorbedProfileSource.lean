import Unified.Theory12.HeatAbsorbedProfileODE
import Unified.Theory12.HeatAbsorbedProfileTail
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {f : ℝ → ℝ} {A : Set (ℝ → ℝ)}
structure Coeff (γ : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < γ
  lt : γ < 1
  cont : Continuous f
  supp : HasCompactSupport f
  nn : ∀ x, 0 ≤ f x

theorem Coeff.bound (h : Coeff γ f) : ∃ C ≥ 0, ∀ x, f x ≤ C := by
  obtain ⟨C,hC⟩ := h.supp.exists_bound_of_continuous h.cont
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => (le_abs_self _).trans (hC x)⟩

theorem src_env (h : Coeff γ f) {C : ℝ} (c : ∀ x, f x ≤ C)
    (hr : 0 ≤ r) {x : ℝ} (hx : 0 ≤ g x) :
    |src γ f g r x| ≤ f x + C*|g x| := by
  rw [abs_of_nonneg hx]
  exact (src_bound h.pos h.lt h.nn hx hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (c x) hx))

theorem src_int (h : Coeff γ f) (i : Integrable g) (p : 0 ≤ᵐ[volume] g) (hr : 0 ≤ r) :
    Integrable (src γ f g r) := by
  obtain ⟨C,_,c⟩ := h.bound
  refine ((h.cont.integrable_of_hasCompactSupport h.supp).add (i.abs.const_mul C)).mono' ?_
    (p.mono fun x e => src_env h c hr (g:=g) e)
  have m := i.aestronglyMeasurable.aemeasurable
  have q := h.cont.measurable
  unfold src z
  exact (q.aemeasurable.mul ((((m.pow_const (1-γ)).sub
    (measurable_const.mul (measurable_const.mul q)).aemeasurable).max
      aemeasurable_const |>.pow_const (1-γ)⁻¹).pow_const γ)).aestronglyMeasurable

abbrev Time := ↥(Icc (0:ℝ) 1)
def valSrc (γ : ℝ) (f : ℝ → ℝ) (a : One × Time) :=
  src γ f (fun x => |a.1 x|) a.2.val

theorem one_int (a : One) : Integrable (fun x => |a x|) :=
  (memLp_one_iff_integrable.mp (Lp.memLp a)).abs

theorem val_int (h : Coeff γ f) (a : One × Time) : Integrable (valSrc γ f a) :=
  src_int h (one_int _) (ae_of_all _ fun _ => abs_nonneg _) a.2.property.1

def mapSrc (h : Coeff γ f) (a : One × Time) : One := (val_int h a).toL1 _

theorem val_bound (h : Coeff γ f) {C : ℝ} (c : ∀ x, f x ≤ C) (a : One × Time) (x : ℝ) :
    |valSrc γ f a x| ≤ f x + C * |a.1 x| := by
  simpa only [valSrc,abs_abs] using src_env h c a.2.property.1
    (g:=fun x => |a.1 x|) (x:=x) (abs_nonneg _)

theorem val_limit (h : Coeff γ f) {a : One × Time} {b : ℕ → One × Time}
    (l : Tendsto b atTop (𝓝 a)) {x : ℝ} (p : Tendsto (fun n => (b n).1 x) atTop (𝓝 (a.1 x))) :
    Tendsto (fun n => valSrc γ f (b n) x) atTop (𝓝 (valSrc γ f a x)) := by
  have hr : Tendsto (fun n => (b n).2.val) atTop (𝓝 a.2.val) := (continuous_subtypeVal.tendsto a.2).comp l.snd_nhds
  have q := sub_nonneg.mpr h.lt.le
  exact (((Real.continuous_rpow_const (inv_nonneg.mpr q)).continuousAt.tendsto.comp
    ((((Real.continuous_rpow_const q).continuousAt.tendsto.comp p.abs).sub
      ((hr.mul_const (f x)).const_mul (1-γ))).max (tendsto_const_nhds (x:=(0:ℝ))))).rpow_const
        (.inr h.pos.le)).const_mul (f x)

theorem src_limit (h : Coeff γ f) {a : One × Time} {b : ℕ → One × Time}
    (l : Tendsto b atTop (𝓝 a)) (p : ∀ᵐ x ∂volume, Tendsto (fun n => (b n).1 x) atTop (𝓝 (a.1 x))) :
    Tendsto (fun n => mapSrc h (b n)) atTop (𝓝 (mapSrc h a)) := by
  obtain ⟨C,hC,c⟩ := h.bound
  let err (i : ℕ) (x : ℝ) := |valSrc γ f (b i) x - valSrc γ f a x|
  let cost (i : ℕ) (x : ℝ) := C * |(b i).1 x-a.1 x|
  let rem (i : ℕ) (x : ℝ) := max (err i x-cost i x) 0
  have ei i : Integrable (err i) := ((val_int h _).sub (val_int h _)).abs
  have ci (i) : Integrable (cost i) :=
    ((memLp_one_iff_integrable.mp (Lp.memLp (b i).1)).sub
      (memLp_one_iff_integrable.mp (Lp.memLp a.1))).abs.const_mul _
  have ri i : Integrable (rem i) :=
    ((ei i).sub (ci i)).pos_part
  have rc : Tendsto (fun i => ∫ x, rem i x) atTop (𝓝 0) := by
    rw [← integral_zero (μ:=(volume : Measure ℝ)) (G:=ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => 2*(f x+C*|a.1 x|))
      (fun i => (ri i).aestronglyMeasurable)
      (((h.cont.integrable_of_hasCompactSupport h.supp).add ((one_int a.1).const_mul C)).const_mul 2)
      ?_ ?_
    · intro i
      filter_upwards with x
      unfold rem err cost
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      apply max_le _ (mul_nonneg (by norm_num) (add_nonneg (h.nn x) (by positivity)))
      have d := mul_le_mul_of_nonneg_left (abs_sub_le ((b i).1 x) (a.1 x) 0) hC
      rw [sub_zero,sub_zero] at d
      linarith [abs_sub (valSrc γ f (b i) x) (valSrc γ f a x),val_bound h c a x,val_bound h c (b i) x]
    filter_upwards [p] with x hx
    simpa only [sub_self,abs_zero,mul_zero,max_self] using
      ((((val_limit h l hx).sub_const (valSrc γ f a x)).abs.sub (((hx.sub_const (a.1 x)).abs).const_mul C)).max
        (tendsto_const_nhds (x:=(0:ℝ))))
  rw [tendsto_iff_dist_tendsto_zero]
  have cl : Tendsto (fun i => C * dist (b i).1 a.1) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp l.fst_nhds).const_mul C
  have rcl := rc.add cl
  rw [add_zero] at rcl
  refine squeeze_zero (fun _ => dist_nonneg) ?_ rcl
  intro i
  rw [one_dist,one_dist,← integral_const_mul,← integral_add (ri i) (ci i)]
  have e : (∫ x, |mapSrc h (b i) x - mapSrc h a x|) = ∫ x, err i x := by
    apply integral_congr_ae
    filter_upwards [(val_int h (b i)).coeFn_toL1,(val_int h a).coeFn_toL1] with x hx hy
    rw [mapSrc,mapSrc,hx,hy]
  rw [e]
  exact integral_mono (ei i) ((ri i).add (ci i))
    (fun x => sub_le_iff_le_add.mp (le_max_left _ _))

end HAP
end Unified.Theory12
