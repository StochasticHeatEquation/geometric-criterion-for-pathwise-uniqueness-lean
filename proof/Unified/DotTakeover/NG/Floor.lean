import Unified.DotTakeover.NG.Shape
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

def positiveDomain : Set (Vec 3) := {x | 0 < x 0}

theorem positive_open : IsOpen positiveDomain :=
  isOpen_lt continuous_const (continuous_apply _)

theorem extend_positive {φ : Vec 3 → ℝ} (h : ContDiffOn ℝ 2 φ positiveDomain)
    {d : ℝ} (hd : 0 < d) :
    ∃ ψ : Vec 3 → ℝ, ContDiff ℝ 2 ψ ∧ ∀ x, d ≤ x 0 → ψ =ᶠ[𝓝 x] φ := by
  let q := fun x : Vec 3 => 4*x 0/d-1
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  let ψ := fun x => Real.smoothTransition (q x) * φ x
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x hx => ?_⟩
  · by_cases hx : 0 < x 0
    · have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
      exact (hc.comp hq).contDiffAt.mul (h.contDiffAt (positive_open.mem_nhds hx))
    · have hh : q x < 0 := sub_neg.mpr ((div_lt_iff₀ hd).mpr (by linarith))
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(hq.continuous.tendsto x).eventually (gt_mem_nhds hh)] with z hz
      unfold ψ
      rw [Real.smoothTransition.zero_of_nonpos hz.le,zero_mul]
  · have hh : 1 < q x := by
      have hp : 2 < 4*x 0/d := (lt_div_iff₀ hd).mpr (by linarith)
      unfold q; linarith
    filter_upwards [(hq.continuous.tendsto x).eventually (lt_mem_nhds hh)] with z hz
    exact (congrArg (fun a => a * φ z) (Real.smoothTransition.one_of_one_le hz.le)).trans
      (one_mul _)

theorem directional_congr {φ ψ : Vec 3 → ℝ} {x : Vec 3} (h : φ =ᶠ[𝓝 x] ψ)
    (v : Vec 3) : directional φ x v = directional ψ x v := by
  have ht : Tendsto (fun b : ℝ => x + b • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun b : ℝ => x+b • v) by fun_prop).tendsto 0
  exact (h.comp_tendsto ht).deriv_eq

theorem rightSecond_congr {V W : FiniteMeasure ℝ → ℝ} {ρ : FiniteMeasure ℝ} {y : ℝ}
    (h : ∀ b : ℝ, 0 ≤ b → V (move ρ y b) = W (move ρ y b)) :
    rightSecond V ρ y = rightSecond W ρ y := by
  have he (s : ℝ) (hs : 0 ≤ s) :
      derivWithin (fun b => V (move ρ y b)) (Ici 0) s =
      derivWithin (fun b => W (move ρ y b)) (Ici 0) s :=
    Filter.EventuallyEq.derivWithin_eq
      ((show ∀ᶠ b in 𝓝[Ici 0] s, 0 ≤ b from self_mem_nhdsWithin).mono fun b hb => h b hb) (h s hs)
  exact Filter.EventuallyEq.derivWithin_eq
    ((show ∀ᶠ b in 𝓝[≥] (0:ℝ), 0 ≤ b from self_mem_nhdsWithin).mono fun b hb => he b hb) (he 0 le_rfl)

theorem weight_floor {a h : ℝ} (ha : 0 < a) (hh : a ≤ h) (x k : ℝ)
    {n : ℕ} (hn : 0 < n) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ : FiniteMeasure ℝ, 1/(n:ℝ) ≤ anchor a ρ →
      d ≤ Gaussian.pair ρ (Theory09.weight h k x) := by
  obtain ⟨c,B,hc,hB,hw⟩ := weight_window ha hh |x| k
  refine ⟨c*(1/(n:ℝ)),by positivity,fun ρ hρ => ?_⟩
  refine (mul_le_mul_of_nonneg_left hρ hc.le).trans ?_
  rw [anchor,← integral_const_mul]
  have ht : 0 < a/2 := by positivity
  have hi : Integrable (heatKernel (a/2)) (ρ : Measure ℝ) := by
    apply Integrable.of_bound (continuous_heatKernel ht).aestronglyMeasurable (heatKernel (a/2) 0)
    filter_upwards with y
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero ht _
  exact integral_mono (hi.const_mul c) ((Test.heat (ha.trans_le hh) k x).integrable ρ)
    fun y => (hw h ⟨hh,le_rfl⟩ x le_rfl y).1

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem terminal_floor (H : Paths.PathData P F 2 μ X u) (ha : 0 < a) (j : ℝ)
    (n : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u a j n T t
    ∀ᵐ ω ∂P, X (endTime σ t ω) ω = μ ∨
      (1/(n:ℝ) ≤ anchor a (X (endTime σ t ω) ω) ∧ 1/(n:ℝ) ≤ anchor a μ) := by
  intro σ
  filter_upwards [H.gaussian rfl,H.cadlag,H.initial] with ω hc hd hi
  let s := endTime σ t ω
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs|hs
  · exact Or.inl ((congrArg (fun r => X r ω) hs.symm).trans hi)
  have hle : (s : WithTop ℝ≥0) ≤ σ ω :=
    (endTime_eq (σ := σ) (t := t) (fun _ => min_le_left ..) ω).le
  simp only [σ,shapeStop,le_min_iff,WithTop.coe_le_coe] at hle
  have he := anchor_left hd ha hs hle.2.2.1
  rw [(hc.continuousAt.continuousWithinAt (s := Iic s)).leftLim_eq] at he
  refine Or.inr ⟨he,le_of_not_gt fun h => hle.2.2.1.not_gt
    ((floorStop_lt a n s).mpr ⟨0,hs,?_⟩)⟩
  simpa only [hi] using h

end Unified.NG
