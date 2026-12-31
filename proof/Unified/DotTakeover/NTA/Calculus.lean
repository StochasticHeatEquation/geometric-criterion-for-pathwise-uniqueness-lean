import Unified.Theory09.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The approximation is in both physical variables. The axis false is the
first coordinate, true the second. D is the usual directional derivative
on smooth functions. Along an axis it agrees with the scalar derivative.
-/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Unified.NTA

abbrev Plane := ℝ × ℝ
abbrev Field2 := Plane → ℝ

def basis (a : Bool) : Plane := if a then (0,1) else (1,0)

def coord (a : Bool) (p : Plane) : ℝ := if a then p.2 else p.1

def line (a : Bool) (p : Plane) (t : ℝ) : Plane :=
  if a then (p.1,t) else (t,p.2)

@[simp] theorem line_self (a : Bool) (p : Plane) : line a p (coord a p) = p := by
  cases a <;> rfl

def D (a : Bool) (F : Field2) (p : Plane) := fderiv ℝ F p (basis a)

def ten (u v : ℝ → ℝ) (p : Plane) := u p.1 * v p.2

variable {F G : Field2} {u v : ℝ → ℝ}

theorem smooth_D (a : Bool) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (D a F) := by
  exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := basis a))

theorem smooth_ten (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (ten u v) :=
  (hu.comp contDiff_fst).mul (hv.comp contDiff_snd)

theorem D_line (a : Bool) (hF : ContDiff ℝ ∞ F) (p : Plane) (t : ℝ) :
    HasDerivAt (fun z => F (line a p z)) (D a F (line a p t)) t := by
  have hl : HasDerivAt (line a p) (basis a) t := by
    cases a
    · exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t p.2)
    · exact (hasDerivAt_const t p.1).prodMk (hasDerivAt_id' t)
  exact (hF.differentiable (by simp) (line a p t)).hasFDerivAt.comp_hasDerivAt t hl

theorem D_at (a : Bool) (hF : ContDiff ℝ ∞ F) (p : Plane) :
    HasDerivAt (fun z => F (line a p z)) (D a F p) (coord a p) := by
  simpa only [line_self] using D_line a hF p (coord a p)

theorem D_x (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    D false F (x,y) = deriv (fun u => F (u,y)) x :=
  (D_at false hF (x,y)).deriv.symm

theorem D_y (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    D true F (x,y) = deriv (fun v => F (x,v)) y :=
  (D_at true hF (x,y)).deriv.symm

theorem D_add (a : Bool) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    D a (fun p => F p + G p) = fun p => D a F p + D a G p := by
  funext p
  exact (D_at a (hF.add hG) p).deriv.symm.trans
    ((D_at a hF p).add (D_at a hG p)).deriv

theorem D_sub (a : Bool) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    D a (fun p => F p - G p) = fun p => D a F p - D a G p := by
  funext p
  exact (D_at a (hF.sub hG) p).deriv.symm.trans
    ((D_at a hF p).sub (D_at a hG p)).deriv

theorem D_mul (a : Bool) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    D a (fun p => F p * G p) = fun p => D a F p * G p + F p * D a G p := by
  funext p
  have H := ((D_at a hF p).mul (D_at a hG p)).deriv
  simp only [line_self] at H
  exact (D_at a (hF.mul hG) p).deriv.symm.trans H

theorem D_const_mul (a : Bool) (hF : ContDiff ℝ ∞ F) (b : ℝ) :
    D a (fun p => b * F p) = fun p => b * D a F p := by
  funext p
  exact (D_at a ((contDiff_const (c := b)).mul hF) p).deriv.symm.trans
    ((D_at a hF p).const_mul b).deriv

theorem D_div (a : Bool) (hF : ContDiff ℝ ∞ F) (b : ℝ) :
    D a (fun p => F p / b) = fun p => D a F p / b := by
  funext p
  have h : ContDiff ℝ ∞ (fun q => F q / b) := by
    simp only [div_eq_mul_inv]
    exact hF.mul contDiff_const
  exact (D_at a h p).deriv.symm.trans ((D_at a hF p).div_const b).deriv

theorem D_ten_x (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D false (ten u v) = ten (deriv u) v := by
  funext p
  rcases p with ⟨x,y⟩
  rw [D_x (smooth_ten hu hv)]
  exact ((hu.differentiable (by simp) x).hasDerivAt.mul_const (v y)).deriv

theorem D_ten_y (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D true (ten u v) = ten u (deriv v) := by
  funext p
  rcases p with ⟨x,y⟩
  rw [D_y (smooth_ten hu hv)]
  exact ((hv.differentiable (by simp) y).hasDerivAt.const_mul (u x)).deriv

private theorem DD_eval (a b : Bool) (hF : ContDiff ℝ ∞ F) (p : Plane) :
    D a (D b F) p = fderiv ℝ (fderiv ℝ F) p (basis a) (basis b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := ∞) le_rfl).differentiable (by simp) p
  have hc : DifferentiableAt ℝ (fun _ : Plane => basis b) p :=
    (show ContDiff ℝ ∞ (fun _ : Plane => basis b) from contDiff_const).differentiable (by simp) p
  unfold D
  rw [fderiv_clm_apply hd hc]
  simp

theorem D_comm (a b : Bool) (hF : ContDiff ℝ ∞ F) :
    D a (D b F) = D b (D a F) := by
  funext p
  rw [DD_eval a b hF, DD_eval b a hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- Finite separated smooth sums before the common spatial cutoff. -/
inductive Split : Field2 → Prop
  | pure (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      Split (ten u v)
  | add {F G : Field2} : Split F → Split G → Split (fun p => F p + G p)

theorem Split.smooth (h : Split F) : ContDiff ℝ ∞ F := by
  induction h with
  | pure _ _ hu hv => exact smooth_ten hu hv
  | add _ _ ih ik => exact ih.add ik

theorem Split.mul (h : Split F) (k : Split G) : Split (fun p => F p * G p) := by
  induction h with
  | pure u v hu hv =>
    induction k with
    | pure r s hr hs =>
      convert Split.pure (fun t => u t * r t) (fun t => v t * s t)
        (hu.mul hr) (hv.mul hs) using 1
      funext p
      unfold ten
      ring
    | add _ _ ih ik =>
      simp only [mul_add]
      exact .add ih ik
  | add _ _ ih ik =>
    simp only [add_mul]
    exact .add ih ik

theorem split_fst (hu : ContDiff ℝ ∞ u) : Split (fun p => u p.1) := by
  have h := Split.pure u (fun _ => 1) hu contDiff_const
  unfold ten at h
  simpa only [mul_one] using h

theorem split_snd (hv : ContDiff ℝ ∞ v) : Split (fun p => v p.2) := by
  have h := Split.pure (fun _ => 1) v contDiff_const hv
  unfold ten at h
  simpa only [one_mul] using h

private def splitAlg : Subalgebra ℝ C(Plane, ℝ) where
  carrier := {f | Split (fun p => f p)}
  add_mem' := fun {_a _b} hf hg => Split.add hf hg
  mul_mem' := fun {_a _b} hf hg => Split.mul hf hg
  algebraMap_mem' := fun r => split_fst (u := fun _ => r) contDiff_const

private theorem split_separates : splitAlg.SeparatesPoints := by
  intro x y h
  by_cases he : x.1 = y.1
  · have hne : x.2 ≠ y.2 := fun hy => h (Prod.ext he hy)
    let g : C(Plane, ℝ) := ⟨Prod.snd, continuous_snd⟩
    have hg : g ∈ splitAlg := split_snd (v := id) contDiff_id
    exact ⟨_, ⟨g, hg, rfl⟩, hne⟩
  · let g : C(Plane, ℝ) := ⟨Prod.fst, continuous_fst⟩
    have hg : g ∈ splitAlg := split_fst (u := id) contDiff_id
    exact ⟨_, ⟨g, hg, rfl⟩, he⟩

def box (R : ℝ) := (Icc (-R) R) ×ˢ (Icc (-R) R)

def Near (R e : ℝ) (G F : Field2) : Prop := ∀ p ∈ box R, |G p - F p| ≤ e

theorem split_uniform (hF : ContDiff ℝ ∞ F) (R : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ G, Split G ∧ Near R e G F := by
  have hK : IsCompact (box R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg, ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      split_separates ⟨F,hF.continuous⟩ hK he
  refine ⟨g,hg,fun p hp => ?_⟩
  simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using (ha p hp).le

end Unified.NTA
