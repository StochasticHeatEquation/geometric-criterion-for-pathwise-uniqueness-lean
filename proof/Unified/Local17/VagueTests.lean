import Mathlib.Analysis.Calculus.ContDiff.Defs
import Unified.Local17.FiniteExtraction
import Unified.Local17.VariationCost
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Compactly supported tests on the actual Y-sublevels. They control a
finite cover without assuming weak compactness of the finite measures. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def test (g : ℝ → ℝ) (μ : State) := ∫ x, g x ∂(μ.val : Measure ℝ)

theorem test_bound {g : ℝ → ℝ} (cg : Continuous g) (sg : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, |test g μ| ≤ C * Y μ := by
  have ht : (0:ℝ) < 128 := by norm_num
  have c := cg.div (continuous_heatKernel ht) (fun x => (heatKernel_pos ht x).ne')
  have s : HasCompactSupport (fun x => g x / heatKernel 128 x) := by
    simp_rw [div_eq_mul_inv]
    exact sg.mul_right
  obtain ⟨C, h⟩ := s.exists_bound_of_continuous c
  have cp := (norm_nonneg _).trans (h 0)
  refine ⟨C, cp, fun μ => ?_⟩
  have pt (x) : ‖g x‖ ≤ C * heatKernel 128 x := by
    have e := h x
    rw [norm_div, Real.norm_of_nonneg (heatKernel_nonneg _ _)] at e
    exact (div_le_iff₀ (heatKernel_pos ht x)).mp e
  unfold test Y moment
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((moment_int μ.val ht).const_mul C) (ae_of_all _ pt)

theorem test_cover {L δ : ℝ} (hd : 0 < δ) {m : ℕ} (g : Fin m → ℝ → ℝ)
    (cg : ∀ i, Continuous (g i)) (sg : ∀ i, HasCompactSupport (g i)) :
    ∃ s : Set State, s.Finite ∧ ∀ μ ∈ box Y Z L, ∃ ν ∈ s, ν ∈ box Y Z L ∧
      |Z μ - Z ν| < δ ∧ ∀ i, |test (g i) μ - test (g i) ν| < δ := by
  choose C hc h using fun i => test_bound (cg i) (sg i)
  let U : State → Option (Fin m) → ℝ := fun μ i => Option.elim i (Z μ) (fun j => test (g j) μ)
  let B : Option (Fin m) → ℝ := fun i => Option.elim i (Real.sqrt 128 * L) (fun j => C j * L)
  have cp := isCompact_univ_pi (fun i => isCompact_Icc (a := -B i) (b := B i))
  have sub : U '' box Y Z L ⊆ univ.pi (fun i => Icc (-B i) (B i)) := by
    rintro _ ⟨μ,hμ,rfl⟩ i _
    apply abs_le.mp
    cases i with
    | none =>
      change |Z μ| ≤ Real.sqrt 128 * L
      rw [abs_of_nonneg (zn μ)]
      exact (narrow_le μ).trans (mul_le_mul_of_nonneg_left hμ.1 (Real.sqrt_nonneg _))
    | some j => exact (h j μ).trans (mul_le_mul_of_nonneg_left hμ.1 (hc j))
  obtain ⟨t,subt,ft,cov⟩ := Metric.finite_approx_of_totallyBounded
    (cp.totallyBounded.subset sub) δ hd
  have sel (x : t) : ∃ ν ∈ box Y Z L, U ν = x.val := subt x.property
  choose a ha ea using sel
  let _ := ft.fintype
  refine ⟨range a, finite_range a, fun μ hμ => ?_⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (cov (mem_image_of_mem U hμ))
  let x : t := ⟨y,hy⟩
  have d : dist (U μ) (U (a x)) < δ := by
    rw [ea x]
    exact hy'
  have e := (dist_pi_lt_iff hd).mp d
  simp only [Real.dist_eq] at e
  exact ⟨a x, mem_range_self x, ha x, e none, fun i => e (some i)⟩

open scoped ContDiff in
/-- Finite-test form of the image equicontinuity clause of zoom-smoothing.
It concerns P applied to combined-norm families, not resolvents or limits. -/
def testSmoothing (P : Kernel State State) (θ : ℝ) : Prop :=
  ∀ (f : ℕ → State → ℝ) (A : ℝ), (∀ n, Measurable (f n)) →
    (∀ n, CombinedBound V (modulus Y cost θ) (f n) A) →
    ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (g : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ i, HasCompactSupport (g i)) ∧
        ∀ μ, Y μ ≤ L → ∀ ν, Y ν ≤ L →
          (∀ i, |test (g i) μ - test (g i) ν| < δ) →
          ∀ n, |act P (f n) μ - act P (f n) ν| ≤ ε

theorem resolvent_cover {P : Kernel State State} {θ A r : ℝ}
    {f : ℕ → State → ℝ} {l D : ℕ → ℝ}
    (sm : testSmoothing P θ) (mf : ∀ n, Measurable (f n))
    (bd : ∀ n, CombinedBound V (modulus Y cost θ) (f n) A)
    (hr : 0 < r) (hl : ∀ n, r < l n) (hd : ∀ n, 1 ≤ D n)
    (recn : ∀ n μ, f n μ = J μ / D n + (l n)⁻¹ * act P (f n) μ) :
    finiteOsc f := by
  intro L hL ε he
  obtain ⟨m,g,δ,hδ,cg,sg,modu⟩ := sm f A mf bd L hL (r * (ε/2)) (by positivity)
  obtain ⟨s,fs,cov⟩ := test_cover (L := L) (lt_min hδ (half_pos he)) g (fun i => (cg i).continuous) sg
  refine ⟨s,fs,fun μ hμ => ?_⟩
  obtain ⟨ν,hs,hν,hz,ht⟩ := cov μ hμ
  refine ⟨ν,hs,fun n => ?_⟩
  have a : |J μ - J ν| ≤ ε/2 :=
    (probe_lipschitz (zn μ) (zn ν)).trans (lt_min_iff.mp hz).2.le
  have b := modu μ hμ.1 ν hν.1 (fun i => (lt_min_iff.mp (ht i)).1) n
  have dp := zero_lt_one.trans_le (hd n)
  have lp := hr.trans (hl n)
  have u : |(J μ - J ν) / D n| ≤ ε/2 := by
    rw [abs_div, abs_of_pos dp]
    exact (div_le_self (abs_nonneg _) (hd n)).trans a
  have v : |(l n)⁻¹ * (act P (f n) μ - act P (f n) ν)| ≤ ε/2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr lp), inv_mul_le_iff₀ lp]
    exact b.trans (mul_le_mul_of_nonneg_right (hl n).le (half_pos he).le)
  rw [recn n μ, recn n ν, add_sub_add_comm, ← sub_div, ← mul_sub]
  exact (abs_add_le _ _).trans ((add_le_add u v).trans_eq (add_halves ε))

end Unified.Local17.Physical
