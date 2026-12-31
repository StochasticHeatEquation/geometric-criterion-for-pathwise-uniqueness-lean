import Unified.Gaussian
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.FiniteMeasure

open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction ContDiff ENNReal
noncomputable section
namespace Unified.Theory07

variable {J : Type*} [Fintype J]

/-- Select from the convex hull of all test vectors at once. -/
private theorem select_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ]
    (f : J → ℝ →ᵇ ℝ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (n : ℕ) (x d : Fin n → ℝ), Function.Injective x ∧ (∀ i, 0 < d i) ∧
      (∑ i, d i) = μ.real univ ∧
      ∀ j, |(∑ i, d i * f j (x i)) - ∫ y, f j y ∂μ| < ε j / 4 := by
  classical
  let M := μ.real univ
  have hM : 0 < M := measureReal_univ_pos
  let v := fun y : ℝ => fun j : J => f j y
  have hi : Integrable v μ := integrable_pi_iff.mpr fun j => (f j).integrable μ
  let a := ⨍ y, v y ∂μ
  have ha : a ∈ closure (convexHull ℝ (range v)) :=
    (convex_convexHull ℝ (range v)).closure.average_mem isClosed_closure
      (ae_of_all _ fun y => subset_closure (subset_convexHull ℝ _ (mem_range_self y))) hi
  have he (j : J) : M * a j = ∫ y, f j y ∂μ := by
    let L : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hv : (∫ y, f j y ∂μ) = (∫ y, v y ∂μ) j := L.integral_comp_comm hi
    rw [hv]
    dsimp only [a]
    rw [average_eq,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
  have hh : ∀ᶠ z in 𝓝 a, ∀ j, |M * z j - ∫ y, f j y ∂μ| < ε j / 4 := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun z : J → ℝ => |M * z j - ∫ y, f j y ∂μ|) :=
      ((continuous_const.mul (continuous_apply j)).sub continuous_const).abs
    have ht : |M * a j - ∫ y, f j y ∂μ| < ε j / 4 := by
      rw [he,sub_self,abs_zero]
      exact div_pos (hε j) (by norm_num)
    exact (hc.tendsto a).eventually (gt_mem_nhds ht)
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_nhds.mp ha _ hh
  rw [convexHull_range_eq_exists_affineCombination] at ht
  obtain ⟨s,w,hw,hs,rfl⟩ := ht
  rw [Finset.affineCombination_eq_linear_combination s v w hs] at hz
  let t := s.filter fun y => 0 < w y
  let x := fun i : Fin t.card => (t.equivFin.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp t.equivFin.symm.injective
  have hw' (i) : 0 < w (x i) := (Finset.mem_filter.mp (t.equivFin.symm i).property).2
  have reindex (g : ℝ → ℝ) (hg : ∀ y, w y = 0 → g y = 0) :
      ∑ i, g (x i) = ∑ y ∈ s, g y := by
    calc
      _ = ∑ y : ↥t, g y.val := Fintype.sum_equiv t.equivFin.symm _ _ (fun _ => rfl)
      _ = ∑ y ∈ t, g y := t.sum_attach g
      _ = _ := Finset.sum_filter_of_ne fun y hy hn =>
        (hw y hy).lt_of_ne (fun e => hn (hg y e.symm))
  refine ⟨t.card,x,fun i => M * w (x i),hx,fun i => mul_pos hM (hw' i),?_,?_⟩
  · rw [← Finset.mul_sum,reindex w (fun _ h => h),hs,mul_one]
  intro j
  simp only [mul_assoc,← Finset.mul_sum]
  rw [reindex (fun y => w y * f j y) (fun y h => by simp [h])]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] using hz j


/-- Each cell is closer to its own centre than to any rival centre. -/
private theorem choose_windows {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (f : J → ℝ →ᵇ ℝ) (δ : J → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ (r : Fin n → ℝ) (ψ : Fin n → ℝ → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i k => Disjoint (ball (x i) (r i)) (ball (x k) (r k))) ∧
      (∀ i, Gaussian.IsTest (ψ i) ∧ 0 ≤ ψ i ∧ ψ i ≠ 0 ∧ (∀ y, ψ i y ≤ 1) ∧
        ψ i (x i) = 1 ∧ tsupport (ψ i) ⊆ ball (x i) (r i)) ∧
      ∀ i, ∀ y ∈ ball (x i) (r i), ∀ j, |f j y - f j (x i)| < δ j := by
  classical
  have h (i : Fin n) : ∀ᶠ y in 𝓝 (x i),
      (∀ k, i ≠ k → dist y (x i) < dist y (x k)) ∧ ∀ j, |f j y - f j (x i)| < δ j := by
    apply Filter.Eventually.and
    · refine eventually_all.mpr fun k => ?_
      by_cases hik : i = k
      · exact Eventually.of_forall fun _ hne => (hne hik).elim
      have hh : dist (x i) (x i) < dist (x i) (x k) := by
        rw [dist_self]
        exact dist_pos.mpr (hx.ne hik)
      exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hh).mono fun _ hy _ => hy
    · refine eventually_all.mpr fun j => ?_
      simpa only [mem_ball,Real.dist_eq] using
        ((f j).continuous.tendsto (x i)).eventually (ball_mem_nhds _ (hδ j))
  choose r hr he using fun i => Metric.mem_nhds_iff.mp (h i)
  let b := fun i => (⟨r i / 4,r i / 2,by linarith [hr i],by linarith [hr i]⟩ :
    ContDiffBump (x i))
  refine ⟨r,fun i => ⇑(b i),hr,?_,?_,fun i _ hy => (he i hy).2⟩
  · intro i k hik
    exact Set.disjoint_left.mpr fun _ hy hz =>
      ((he i hy).1 k hik).not_ge ((he k hz).1 i hik.symm).le
  intro i
  have ho : b i (x i) = 1 := (b i).eventuallyEq_one.eq_of_nhds
  refine ⟨⟨(b i).contDiff,(b i).hasCompactSupport⟩,(b i).nonneg',?_,fun _ => (b i).le_one,ho,?_⟩
  · exact fun e => one_ne_zero (ho.symm.trans (congrFun e (x i)))
  rw [(b i).tsupport_eq]
  exact closedBall_subset_ball (by change r i / 2 < r i; linarith [hr i])


/-- Deterministic approximation in the physical coordinates of zoom-access.
The index set may include any bounded continuous multiples of the heat kernel.
The same centres, masses and windows work for every test and for every choice
of replacement measures concentrated in these windows. -/
theorem zoom_atomic_approx (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0)
    (f : J → ℝ →ᵇ ℝ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (n : ℕ) (x d r : Fin n → ℝ) (ψ : Fin n → ℝ → ℝ),
      0 < n ∧ Function.Injective x ∧ (∀ i, 0 < d i) ∧
      (∑ i, d i) = (μ : Measure ℝ).real univ ∧ (∀ i, 0 < r i) ∧
      Pairwise (fun i k => Disjoint (ball (x i) (r i)) (ball (x k) (r k))) ∧
      Pairwise (fun i k => Disjoint (tsupport (ψ i)) (tsupport (ψ k))) ∧
      (∀ i, Gaussian.IsTest (ψ i) ∧ 0 ≤ ψ i ∧ ψ i ≠ 0 ∧ (∀ y, ψ i y ≤ 1) ∧
        ψ i (x i) = 1 ∧ tsupport (ψ i) ⊆ ball (x i) (r i)) ∧
      (∀ j, (∫ y, f j y ∂(∑ i, ENNReal.ofReal (d i) • Measure.dirac (x i))) =
        ∑ i, d i * f j (x i)) ∧
      (∀ j, |(∑ i, d i * f j (x i)) - Gaussian.pair μ (f j)| < ε j / 4) ∧
      ∀ ν : Fin n → FiniteMeasure ℝ, (∀ i, (ν i : Measure ℝ).real univ = d i) →
        (∀ i, ∀ᵐ y ∂(ν i : Measure ℝ), y ∈ ball (x i) (r i)) →
        ∀ j, |(∫ y, f j y ∂(∑ i, (ν i : Measure ℝ))) - ∑ i, d i * f j (x i)| < ε j / 4 := by
  have : NeZero (μ : Measure ℝ) := ⟨fun h => hμ (FiniteMeasure.toMeasure_injective h)⟩
  let M := (μ : Measure ℝ).real univ
  have hM : 0 < M := measureReal_univ_pos
  obtain ⟨n,x,d,hx,hd,hs,ha⟩ := select_atoms μ f ε hε
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact hM.ne' (hs.symm.trans (by simp))
  let δ := fun j => ε j / 8 / M
  obtain ⟨r,ψ,hr,hb,hψ,ho⟩ := choose_windows hx f δ
    (fun j => div_pos (div_pos (hε j) (by norm_num)) hM)
  refine ⟨n,x,d,r,ψ,hn,hx,hd,hs,hr,hb,?_,hψ,?_,ha,?_⟩
  · exact fun i k hik => (hb hik).mono (hψ i).2.2.2.2.2 (hψ k).2.2.2.2.2
  · intro j
    have hi (i : Fin n) : Integrable (f j) (ENNReal.ofReal (d i) • Measure.dirac (x i)) :=
      ((f j).integrable (Measure.dirac (x i))).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hd i).le,smul_eq_mul]
  intro ν hm hw j
  rw [integral_finsetSum_measure (fun i _ => (f j).integrable _),← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  have he (i : Fin n) :
      |(∫ y, f j y ∂(ν i : Measure ℝ)) - d i * f j (x i)| ≤ δ j * d i := by
    have ht := norm_integral_le_of_norm_le_const (μ := (ν i : Measure ℝ))
      (f := fun y => f j y - f j (x i)) (C := δ j) (by
        filter_upwards [hw i] with y hy
        rw [Real.norm_eq_abs]
        exact (ho i y hy j).le)
    rw [integral_sub ((f j).integrable _) (integrable_const _), integral_const,
      hm i,smul_eq_mul,Real.norm_eq_abs] at ht
    exact ht
  refine (Finset.sum_le_sum fun i _ => he i).trans_lt ?_
  rw [← Finset.mul_sum,hs]
  change ε j / 8 / M * M < ε j / 4
  rw [div_mul_cancel₀ _ hM.ne']
  linarith [hε j]

#check select_atoms
#print axioms select_atoms
#check choose_windows
#print axioms choose_windows
#check zoom_atomic_approx
#print axioms zoom_atomic_approx

end Unified.Theory07
