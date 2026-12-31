module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import SHEClosed.Conditional.Recovery
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Countably many smooth observations for path recovery. -/
open TopologicalSpace Set Metric Filter
open scoped CompactlySupported ContDiff Topology
namespace SHEClosed.Conditional

private def LocalTests (n : ℕ) := {f : C_c(ℝ,ℝ) //
    ContDiff ℝ ∞ f ∧ ∀ x ∉ closedBall (0 : ℝ) n, f x = 0}

private theorem local_dense (n : ℕ) :
    ∃ d : ℕ → LocalTests n, ∀ f : LocalTests n, ∀ ε : ℝ, 0 < ε →
      ∃ j, ∀ x, dist (f.val x) ((d j).val x) < ε := by
  let R : LocalTests n → C(↥(closedBall (0 : ℝ) n),ℝ) := fun f =>
    ⟨fun x => f.val x.val, f.val.continuous.comp continuous_subtypeVal⟩
  have : Nonempty (range R) := ⟨rangeFactorization R ⟨0,contDiff_const,fun _ _ => rfl⟩⟩
  choose d hd using fun j => (denseSeq (range R) j).property
  refine ⟨d, fun f ε he => ?_⟩
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (range R)).exists_dist_lt (rangeFactorization R f) he
  change dist (R f) (denseSeq (range R) j).val < ε at hj
  rw [← hd j] at hj
  refine ⟨j,fun x => ?_⟩
  by_cases h : x ∈ closedBall (0 : ℝ) n
  · exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := R f) (g := R (d j)) ⟨x,h⟩) hj
  · rwa [f.property.2 x h,(d j).property.2 x h,dist_self]

public theorem smooth_dense :
    ∃ F : ℕ × ℕ → C_c(ℝ,ℝ), DenseTests F ∧ ∀ i, ContDiff ℝ ∞ (F i) := by
  choose d hd using local_dense
  refine ⟨fun i => (d i.1 i.2).val, ?_, fun i => (d _ _).property.1⟩
  intro g ε he
  obtain ⟨r,hr⟩ := (g.hasCompactSupport.isCompact.isBounded).subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨f,hf,hfg,hsub⟩ := g.continuous.exists_contDiff_approx ⊤ (ε := fun _ => ε/2)
    continuous_const (fun _ => half_pos he)
  have hz (x) (hx : x ∉ closedBall (0 : ℝ) n) : f x = 0 := by
    by_contra h
    exact hx (closedBall_subset_closedBall hn.le (hr (subset_tsupport _ (hsub h))))
  let u : LocalTests n := ⟨⟨⟨f,hf.continuous⟩,g.hasCompactSupport.mono hsub⟩,hf,hz⟩
  obtain ⟨j,hj⟩ := hd n u (ε/2) (half_pos he)
  refine ⟨(n,j),fun x => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_triangle _ (f x) _).trans ((add_le_add
    ((dist_comm _ _).trans_le (hfg x).le) (hj x).le).trans (le_of_eq (add_halves _)))

public theorem smooth_cutoffs :
    ∃ χ : ℕ → C_c(ℝ,ℝ), (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n y, 0 ≤ χ n y ∧ ‖χ n y‖ ≤ 1) ∧
      (∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1)) ∧
      (∀ n y, χ n y = χ 0 (y / (n+1 : ℝ))) := by
  let B : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f (n : ℕ) (y : ℝ) := B (y / (n+1 : ℝ))
  have hd (n) : ContDiff ℝ ∞ (f n) := B.contDiff.comp (contDiff_id.div_const _)
  have hs (n) : HasCompactSupport (f n) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * (n+1 : ℝ)))
    intro y h
    have h' : 2 * (n+1 : ℝ) < |y| := by simpa [mem_closedBall,Real.dist_eq] using h
    apply B.zero_of_le_dist
    simp only [Real.dist_eq,sub_zero,abs_div,abs_of_pos (show (0 : ℝ) < n+1 by positivity)]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr h'.le
  refine ⟨fun n => ⟨⟨f n,(hd n).continuous⟩,hs n⟩,hd,fun n y => ⟨B.nonneg,?_⟩,?_,?_⟩
  · change ‖B _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg B.nonneg]
    exact B.le_one
  · intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
    symm
    apply B.one_of_mem_closedBall
    simp only [mem_closedBall,Real.dist_eq,sub_zero,abs_div,
      abs_of_pos (show (0 : ℝ) < n+1 by positivity)]
    change |y| / (n+1 : ℝ) ≤ 1
    exact (div_le_one (by positivity : (0 : ℝ) < n+1)).mpr (hn.trans (le_add_of_nonneg_right zero_le_one))
  · intro n y
    change f n y = f 0 _
    simp [f]

end SHEClosed.Conditional
