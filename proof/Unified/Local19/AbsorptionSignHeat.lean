import Unified.HeatLimit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Heat convolution on signed L¹ data, and the approximate identity for
a simultaneous time delay and spatial Gaussian translation. -/
noncomputable section
open MeasureTheory SheTheorem ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
namespace Unified.Local19.AbsorptionSign

abbrev Plane := ℝ × ℝ
abbrev Source := Plane → ℝ
def K (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, heatKernel s (x-y) * f y
def N {X : Type} [MeasureSpace X] (f : X → ℝ) := ∫ x, |f x|
def row (a : Source) (t : ℝ) (x : ℝ) := a (t,x)
def lag (δ : ℝ) (a : Source) (s : ℝ) (p : Plane) := K (δ*s) (row a (p.1-s)) p.2

variable {s t δ : ℝ} {f : ℝ → ℝ} {a : Source}

@[fun_prop] theorem mkern {X : Type*} [MeasurableSpace X] {s x : X → ℝ}
    (hs : Measurable s) (hx : Measurable x) :
    Measurable (fun z => heatKernel (s z) (x z)) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const hs) (by fun_prop) measurable_const

theorem heat_int (hs : 0 < s) (i : Integrable f) :
    Integrable (fun p : Plane => heatKernel s (p.1-p.2) * f p.2) (volume.prod volume) ∧
    (∫ y, ∫ x, |heatKernel s (x-y) * f y|) = N f := by
  have sym (x y : ℝ) : heatKernel s (x-y) = heatKernel s (y-x) := by
    rw [← neg_sub y x,heatKernel_neg]
  have e (y : ℝ) : (∫ x, |heatKernel s (x-y) * f y|) = |f y| := by
    simp_rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _),sym _ y]
    rw [integral_mul_const,integral_heatKernel_sub hs,one_mul]
  refine ⟨(integrable_prod_iff' (((mkern measurable_const (measurable_fst.sub
    measurable_snd)).aestronglyMeasurable).mul
    (i.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).mpr ?_,
    by simp_rw [e]; rfl⟩
  constructor
  · filter_upwards with y
    change Integrable (fun x => heatKernel s (x-y)*f y)
    simpa only [sym y] using (integrable_heatKernel_sub hs y).mul_const (f y)
  · change Integrable (fun y => ∫ x, |heatKernel s (x-y)*f y|)
    simp only [e]; exact i.abs

theorem contract (hs : 0 < s) (i : Integrable f) :
    Integrable (K s f) ∧ N (K s f) ≤ N f := by
  obtain ⟨j,e⟩ := heat_int hs i
  refine ⟨j.integral_prod_left,?_⟩
  unfold N K
  rw [← show (∫ y, ∫ x, |heatKernel s (x-y) * f y|) = ∫ x, |f x| from e,integral_integral_swap (f := fun y x => |heatKernel s (x-y)*f y|) j.abs.swap]
  refine integral_mono j.integral_prod_left.abs j.integral_norm_prod_left ?_
  intro x
  exact abs_integral_le_integral_abs

theorem semigroup (hs : 0 < s) (ht : 0 < t) (i : Integrable f) (x : ℝ) :
    K s (K t f) x = K (s+t) f x := by
  have j : Integrable (fun p : Plane =>
      heatKernel s (x-p.1) * (heatKernel t (p.1-p.2)*f p.2)) (volume.prod volume) := by
    refine (((heat_int ht i).1.norm).const_mul (heatKernel s 0)).mono'
      ((mkern measurable_const (measurable_const.sub measurable_fst)).aestronglyMeasurable.mul
        (heat_int ht i).1.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hs _) (norm_nonneg _)
  unfold K
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y z => heatKernel s (x-y) *
    (heatKernel t (y-z)*f z)) j]
  simp_rw [← mul_assoc,integral_mul_const,integral_heatKernel_mul_heatKernel hs ht]

abbrev gauss := gaussianReal 0 1

theorem scaling (hs : 0 < s) (mf : Measurable f) (x : ℝ) :
    K s f x = ∫ z, f (Real.sqrt s*z+x) ∂gauss := by
  have hv : (⟨s,hs.le⟩ : ℝ≥0) ≠ 0 := by
    intro h; exact hs.ne' (congrArg (fun v : ℝ≥0 => (v : ℝ)) h)
  have hm : gauss.map (fun z => Real.sqrt s*z+x) = gaussianReal x ⟨s,hs.le⟩ := by
    unfold gauss
    rw [show (fun z => Real.sqrt s*z+x) = (· + x) ∘ (Real.sqrt s * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
      gaussianReal_map_add_const,mul_zero,zero_add,mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt hs.le)
  rw [← integral_map_of_stronglyMeasurable (φ := fun z => Real.sqrt s*z+x)
    (by fun_prop) mf.stronglyMeasurable,hm,integral_gaussianReal_eq_integral_smul hv]
  simp only [K,heatKernel_sub_eq_gaussianPDFReal hs,smul_eq_mul]

def shifted (δ s z : ℝ) (p : Plane) : Plane := (-s,Real.sqrt (δ*s)*z) + p

theorem lag_meas (ma : Measurable a) (δ : ℝ) :
    Measurable (Function.uncurry (lag δ a)) := by
  unfold Function.uncurry lag K row
  exact (show StronglyMeasurable
    (fun z : (ℝ × Plane) × ℝ => heatKernel (δ*z.1.1) (z.1.2.2-z.2) *
      a (z.1.2.1-z.1.1,z.2)) from
    ((mkern (by fun_prop) (by fun_prop)).mul (ma.comp (by fun_prop))).stronglyMeasurable
    ).integral_prod_right'.measurable

theorem lag_repr (ma : Measurable a) (hd : 0 < δ) (hs : 0 < s) (p : Plane) :
    lag δ a s p = ∫ z, a (shifted δ s z p) ∂gauss := by
  rw [lag,scaling (f:=row a (p.1-s)) (mul_pos hd hs) (ma.comp (measurable_const.prodMk measurable_id))]
  simp only [row,shifted,sub_eq_neg_add]
  rfl

theorem translation (i : Integrable a) :
    Tendsto (fun q : Plane => N (fun p => a (q+p) - a p)) (𝓝 0) (𝓝 0) := by
  let T (q : Plane) : C(Plane,Plane) := ⟨fun p => q+p,continuous_const.add continuous_id⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.add continuous_snd
  have mp (q : Plane) : MeasurePreserving (T q) volume volume :=
    measurePreserving_add_left volume q
  let A := i.toL1 a
  have c := (continuous_const (y := A)).compMeasurePreservingLp hT mp ENNReal.one_ne_top
  let B q := Lp.compMeasurePreserving (T q) (mp q) A
  have eq (q) : B q =ᵐ[volume] fun p => a (q+p) :=
    (Lp.coeFn_compMeasurePreserving A (mp q)).trans
      ((mp q).quasiMeasurePreserving.ae_eq_comp (i.coeFn_toL1))
  have e : B 0 = A := by
    apply Lp.ext
    simpa only [zero_add] using (eq 0).trans (by simpa only [zero_add] using i.coeFn_toL1.symm)
  have t : Tendsto (fun q => dist (B q) A) (𝓝 0) (𝓝 0) := by
    simpa only [e,dist_self] using ((show Continuous B from c).tendsto 0).dist
      (tendsto_const_nhds (x:=A))
  refine t.congr (fun q => ?_)
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [eq q,i.coeFn_toL1] with p h g
  rw [h,g,Real.dist_eq]

def err (δ : ℝ) (a : Source) (s : ℝ) (p : Plane) := |lag δ a s p - a p|

theorem lag_error (ma : Measurable a) (i : Integrable a) (hd : 0 < δ) :
    Tendsto (fun s => ∫ p, err δ a s p) (𝓝[>] 0) (𝓝 0) := by
  let b := fun s z p => a (shifted δ s z p) - a p
  have mb (s : ℝ) : Measurable (Function.uncurry (b s)) := by
    unfold Function.uncurry b shifted
    exact (ma.comp (by fun_prop)).sub (ma.comp measurable_snd)
  have ib (s z : ℝ) : Integrable (b s z) :=
    ((measurePreserving_add_left volume ((-s,Real.sqrt (δ*s)*z) : Plane)).integrable_comp_of_integrable i).sub i
  have bd (s z : ℝ) : ‖N (b s z)‖ ≤ N a + N a := by
    have k : Integrable (fun p => a (shifted δ s z p)) :=
      (measurePreserving_add_left volume ((-s,Real.sqrt (δ*s)*z) : Plane)).integrable_comp_of_integrable i
    unfold N
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _ : 0 ≤ N (b s z))]
    refine (integral_mono (ib s z).abs (k.abs.add i.abs)
      (fun p => abs_sub _ _)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add k.abs i.abs]
    exact congrArg (· + N a)
      (integral_add_left_eq_self (fun p => |a p|) ((-s,Real.sqrt (δ*s)*z) : Plane))
  have lim : Tendsto (fun s => ∫ z, N (b s z) ∂gauss) (𝓝[>] 0) (𝓝 0) := by
    have l := tendsto_integral_filter_of_dominated_convergence (μ := gauss)
      (l := 𝓝[>] (0:ℝ)) (F := fun s z => N (b s z)) (f := fun _ => (0:ℝ))
      (fun _ => N a + N a)
      (.of_forall fun s => (mb s).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (.of_forall fun s => ae_of_all _ (bd s)) (integrable_const _) (by
        filter_upwards with z
        have t : Tendsto (fun s => ((-s,Real.sqrt (δ*s)*z) : Plane)) (𝓝[>] 0) (𝓝 0) := by
          have c : Continuous (fun s => ((-s,Real.sqrt (δ*s)*z) : Plane)) := by fun_prop
          change Tendsto _ _ (𝓝 ((0,0) : Plane))
          simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        exact (translation i).comp t)
    simpa using l
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have j : Integrable (Function.uncurry (b s)) (gauss.prod volume) :=
    (integrable_prod_iff (mb s).aestronglyMeasurable).mpr
      ⟨ae_of_all _ (ib s),(integrable_const _).mono'
        (mb s).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ (bd s))⟩
  unfold N
  rw [integral_integral_swap (f := fun z p => |b s z p|) j.abs]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _)
    j.integral_norm_prod_right ?_
  filter_upwards [j.prod_left_ae] with p hp
  have g : Integrable (fun z => a (shifted δ s z p)) gauss := by
    exact (hp.add (integrable_const (a p))).congr (ae_of_all _ fun z => sub_add_cancel _ _)
  rw [err,lag_repr ma hd hs]
  have eq : (∫ z, b s z p ∂gauss) = (∫ z, a (shifted δ s z p) ∂gauss) - a p := by
    unfold b
    rw [integral_sub g (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [← eq]
  exact abs_integral_le_integral_abs

end Unified.Local19.AbsorptionSign
