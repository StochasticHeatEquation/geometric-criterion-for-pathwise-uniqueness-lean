import Unified.Theory15.MildAfterCutTest

/- Use the actual time strip Hilbert space, with restriction of the
   existing heat atoms. There is no change of the physical time axis. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

abbrev region (r T : ℝ≥0) : Set (ℝ × ℝ) := Ioo (r:ℝ) (T:ℝ) ×ˢ univ
abbrev slab (r T : ℝ≥0) := (volume : Measure (ℝ × ℝ)).restrict (region r T)
abbrev E (r T : ℝ≥0) : Type := Lp ℝ 2 (slab r T)

scoped instance : MeasurableSpace (E r T) := borel (E r T)
scoped instance : BorelSpace (E r T) := ⟨rfl⟩
scoped instance : SecondCountableTopology (E r T) := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

theorem measurable_region (r T : ℝ≥0) : MeasurableSet (region r T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem slab_eq (r T : ℝ≥0) :
    slab r T = (volume.restrict (Ioc (r:ℝ) (T:ℝ))).prod (volume : Measure ℝ) := by
  rw [slab,region,Measure.volume_eq_prod ℝ ℝ,← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem slab_le (r T : ℝ≥0) : slab r T ≤ Clock.spaceTime T := by
  rw [strip_eq]
  exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo_left r.coe_nonneg) Subset.rfl) le_rfl

def project (r T : ℝ≥0) (x : Conv.Space) : E r T :=
  ((Lp.memLp x).restrict (region r T)).toLp _

theorem project_ae (r T : ℝ≥0) (x : Conv.Space) : project r T x =ᵐ[slab r T] x :=
  ((Lp.memLp x).restrict (region r T)).coeFn_toLp

theorem project_le (r T : ℝ≥0) (x : Conv.Space) : ‖project r T x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (project_ae r T x)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem project_cont (r T : ℝ≥0) : Continuous (project r T) := by
  refine (LipschitzWith.mk_one ?_).continuous
  intro x y
  have hs : project r T (x - y) = project r T x - project r T y := by
    apply Lp.ext
    exact ((project_ae r T _).trans (ae_restrict_of_ae (Lp.coeFn_sub x y))).trans
      (((project_ae r T x).sub (project_ae r T y)).symm.trans (Lp.coeFn_sub _ _).symm)
  rw [dist_eq_norm,dist_eq_norm,← hs]
  exact project_le r T _

theorem project_smul (r T : ℝ≥0) (c : ℝ) (x : Conv.Space) :
    project r T (c • x) = c • project r T x := by
  apply Lp.ext
  filter_upwards [project_ae r T (c • x),project_ae r T x,
    ae_restrict_of_ae (Lp.coeFn_smul c x),Lp.coeFn_smul c (project r T x)] with p hw he hc hs
  rw [hw,hc,hs,Pi.smul_apply,Pi.smul_apply,he]

def atom (r T v : ℝ≥0) (z : ℝ) : E r T := project r T (Conv.atom T v z)

def bracket (T v : ℝ≥0) (z : ℝ) (p : ℝ × ℝ) :=
  if (v:ℝ) < p.1 ∧ p.1 < (T:ℝ) then heatKernel (p.1-v) (p.2-z) else 0

theorem bracket_zero {s : ℝ} (h : s ≤ (v:ℝ)) (T : ℝ≥0) (z y : ℝ) :
    bracket T v z (s,y) = 0 := by simp [bracket,not_lt.mpr h]

theorem atom_ae (r T v : ℝ≥0) (z : ℝ) :
    atom r T v z =ᵐ[slab r T] bracket T v z := by
  refine (project_ae r T _).trans ?_
  filter_upwards [ae_restrict_of_ae (Conv.atom_ae T v z)] with p hp
  rw [hp]
  unfold bracket
  rw [← neg_sub p.2 z,heatKernel_neg]

def observe (r T : ℝ≥0) (G : Mild.Source) : E r T := project r T (Conv.test G)

theorem observe_pair (G : Mild.Source) (x : E r T) :
    inner ℝ (observe r T G) x = ∫ p, G.g p * x p ∂slab r T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(project_ae r T _).trans (ae_restrict_of_ae (Conv.test_ae G))] with p hp
  rw [Real.inner_apply,observe,hp]

theorem atom_pair (G : Mild.Source) (hv : r ≤ v) (z : ℝ) :
    inner ℝ (observe r T G) (atom r T v z) =
      inner ℝ (Conv.test G) (Conv.atom T v z) := by
  have he : Conv.atom T v z =ᵐ[volume] bracket T v z := by
    refine (Conv.atom_ae T v z).trans ?_
    filter_upwards with p
    unfold bracket
    rw [← neg_sub p.2 z,heatKernel_neg]
  have hm : (fun p => G.g p * Conv.atom T v z p) =ᵐ[volume]
      fun p => G.g p * bracket T v z p := (EventuallyEq.rfl (f:=G.g)).mul he
  have hm' : (fun p => G.g p * atom r T v z p) =ᵐ[slab r T]
      fun p => G.g p * bracket T v z p := (EventuallyEq.rfl (f:=G.g)).mul (atom_ae r T v z)
  rw [observe_pair,Conv.test_pair,integral_congr_ae hm,integral_congr_ae hm']
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hn : ¬ ((v:ℝ) < p.1 ∧ p.1 < (T:ℝ)) := fun h =>
    hp ⟨⟨(NNReal.coe_le_coe.mpr hv).trans_lt h.1,h.2⟩,trivial⟩
  simp [bracket,hn]

end Unified.Theory15.AfterCut
