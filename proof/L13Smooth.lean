import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- A deterministic sequence of finite orthogonal projections on the LINE.
   The same sequence will act on zero-extended integrands in both domains. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff RealInnerProductSpace
namespace OrderChain.Smooth

abbrev H := Lp ℝ 2 (volume : Measure ℝ)

def smooth : Submodule ℝ H where
  carrier := {x | ∃ f : ℝ → ℝ, ⇑x =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  zero_mem' := by
    refine ⟨0,Lp.coeFn_zero ℝ 2 volume,?_,contDiff_const⟩
    exact hasCompactSupport_iff_eventuallyEq.mpr EventuallyEq.rfl
  add_mem' := by
    rintro x y ⟨f,hf,hc,hs⟩ ⟨g,hg,kc,ks⟩
    refine ⟨f+g,?_,hc.add kc,hs.add ks⟩
    exact (Lp.coeFn_add x y).trans (hf.add hg)
  smul_mem' := by
    rintro c x ⟨f,hf,hc,hs⟩
    refine ⟨fun z => c • f z,?_,HasCompactSupport.smul_left (f:=fun _ : ℝ => c) hc,
      (show ContDiff ℝ ∞ (fun _ : ℝ => c) from contDiff_const).smul hs⟩
    filter_upwards [Lp.coeFn_smul c x,hf] with z h1 h2
    rw [h1,Pi.smul_apply,h2]

theorem smooth_dense : Dense (smooth : Set H) :=
  Lp.dense_hasCompactSupport_contDiff (p:=2) ENNReal.ofNat_ne_top

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

def seed (i : ℕ) : H := (denseSeq smooth i : smooth)

theorem seed_dense : DenseRange seed :=
  smooth_dense.denseRange_subtypeVal.comp (denseRange_denseSeq smooth) continuous_subtypeVal

def block (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (range fun i : Fin n => seed i.val)

instance (n : ℕ) : FiniteDimensional ℝ (block n) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

lemma block_smooth (n : ℕ) : block n ≤ smooth := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (denseSeq smooth i.val).property

lemma block_mono : Monotone block := by
  intro m n h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨⟨i.val,i.isLt.trans_le h⟩,rfl⟩

structure Frame where
  width : ℕ
  v : Fin width → H
  e : Fin width → ℝ → ℝ
  rep : ∀ i, ⇑(v i) =ᵐ[volume] e i
  compact : ∀ i, HasCompactSupport (e i)
  differentiable : ∀ i, ContDiff ℝ ∞ (e i)
  ortho : Orthonormal ℝ v
  Q : H →L[ℝ] H
  idempotent : ∀ x, Q (Q x) = Q x
  symmetric : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫
  contract : ∀ x, ‖Q x‖ ≤ ‖x‖
  expansion : ∀ x, Q x = ∑ i, ⟪v i,x⟫ • v i

lemma Frame.uniform (R : Frame) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, |R.e i y| ≤ C := by
  choose h hh using fun i =>
    (R.differentiable i).continuous.bounded_above_of_compact_support (R.compact i)
  refine ⟨∑ i, |h i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i y
  rw [← Real.norm_eq_abs]
  exact (hh i y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => |h i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

lemma Frame.mem (R : Frame) (i : Fin R.width) : MemLp (R.e i) 2 volume :=
  (Lp.memLp (R.v i)).ae_eq (R.rep i)

lemma Frame.meas (R : Frame) (i : Fin R.width) : Measurable (R.e i) :=
  (R.differentiable i).continuous.measurable

private lemma rep_ex {n : ℕ} (x : block n) :
    ∃ f : ℝ → ℝ, ⇑(x : H) =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f :=
  block_smooth n x.property

def frame (n : ℕ) : Frame := by
  let U := block n
  let b := stdOrthonormalBasis ℝ U
  exact {
    width := Module.finrank ℝ U
    v := fun i => (b i : H)
    e := fun i => (rep_ex (n:=n) (b i)).choose
    rep := fun i => (rep_ex (n:=n) (b i)).choose_spec.1
    compact := fun i => (rep_ex (n:=n) (b i)).choose_spec.2.1
    differentiable := fun i => (rep_ex (n:=n) (b i)).choose_spec.2.2
    ortho := orthonormal_iff_ite.mpr fun i j => (orthonormal_iff_ite.mp b.orthonormal) i j
    Q := U.starProjection
    idempotent := fun x => Submodule.starProjection_eq_self_iff.mpr
      (U.starProjection_apply_mem x)
    symmetric := U.inner_starProjection_left_eq_right
    contract := U.norm_starProjection_apply_le
    expansion := by
      intro x
      rw [Submodule.starProjection_apply,b.orthogonalProjectionOnto_apply_eq_sum]
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  }

theorem nested {m n : ℕ} (hm : m ≤ n) (x : H) :
    (frame n).Q ((frame m).Q x) = (frame m).Q x := by
  change (block n).starProjection ((block m).starProjection x) = _
  exact Submodule.starProjection_eq_self_iff.mpr
    (block_mono hm ((block m).starProjection_apply_mem x))

theorem strong (x : H) : Tendsto (fun n => (frame n).Q x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (seed_dense x) ε hε
  filter_upwards [eventually_gt_atTop i] with n hn
  have hm : seed i ∈ block n := Submodule.subset_span ⟨⟨i,hn⟩,rfl⟩
  have hle := (block n)ᗮ.norm_starProjection_apply_le (x - seed i)
  rw [map_sub,Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hm,sub_self,sub_zero] at hle
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hi
  exact lt_of_le_of_lt hle hi

end OrderChain.Smooth

#check OrderChain.Smooth.frame
#print axioms OrderChain.Smooth.frame
#print axioms OrderChain.Smooth.strong
