import Unified.Theory05.GridQuadratic
import Unified.Theory05.GridBound

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {C : ℝ} (M : Mesh s t)

omit m in
theorem weight_eq (k : ℕ) (ω : Ω) :
    weight (fun r => q r ω) (fun r => X r ω) M k =
      R X q M k ω + 2 * (q t ω - q s ω) := by
  rw [← M.telescope (fun u => q u ω) k]
  unfold weight R Mesh.total row err diff
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def residual (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (M : Mesh s t) (k : ℕ) (ω : Ω) :=
  totals f (fun u => q u ω) (fun u => X u ω) M k

theorem rem_meas (h : Bounded X q F P C) (f : RealTest) (k : ℕ) :
    Measurable (residual X q f M k) := by
  have hq (u) : Measurable (q u) := (h.meas u).mono (F.le u) le_rfl
  have hx (u) : Measurable (X u) := (h.hx.1 u).measurable.mono (F.le u) le_rfl
  have hm (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (u) :
      Measurable (fun ω => g (q u ω) (X u ω)) :=
    hg.measurable.comp ((hq u).prodMk (hx u))
  have h0 := hm _ f.cont
  have h1 := hm _ f.ca
  have h2 := hm _ f.cx
  have h3 := hm _ f.cxx
  unfold residual totals Mesh.total remainder RealTest.drift
  apply Finset.measurable_fun_sum
  intro i _
  exact (((h0 _).sub (h0 _)).sub (((h2 _).mul ((hx _).sub (hx _))).add
    (((h3 _).div_const 2).mul ((((hx _).sub (hx _)).pow_const 2).sub ((hq _).sub (hq _)))))).sub
    (((h1 _).add ((h3 _).div_const 2)).mul ((hq _).sub (hq _)))

theorem bound_error (hc : 0 ≤ C) {D r w e : ℝ} (hd : 0 ≤ D) (hw : w ≤ r + 4*C)
    (he : |e| ≤ D*w) :
    max 0 (|e| - r^2) ≤ D^2/4 + 4*D*C := by
  exact max_le (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hw hd,sq_nonneg (r-D/2)])

variable [IsProbabilityMeasure P]

theorem residual_limit (h : Bounded X q F P C) (f : RealTest) :
    (∀ k, Integrable (residual X q f M k) P) ∧
      Tendsto (fun k => ∫ ω, |residual X q f M k ω| ∂P) atTop (𝓝 0) := by
  let U k ω := max 0 (|residual X q f M k ω| - R X q M k ω ^ 2)
  obtain ⟨D,hD,hb⟩ := uniform (s := s) (t := t) f C
  have hc := h.pos
  have hw : ∀ᵐ ω ∂P, (∀ u, (q u ω,X u ω) ∈ box C) ∧ ∀ k,
      weight (fun r => q r ω) (fun r => X r ω) M k ≤ R X q M k ω + 4*C := by
    filter_upwards [h.paths] with ω hp
    refine ⟨fun u => ⟨abs_le.mp (hp.2.2.2 u).2,abs_le.mp (hp.2.2.2 u).1⟩,fun k => ?_⟩
    rw [weight_eq M]
    linarith [(abs_le.mp (hp.2.2.2 t).2).2,(abs_le.mp (hp.2.2.2 s).2).1]
  have hi (k) : Integrable (fun ω => R X q M k ω ^ 2) P := (control h (M.mono k) (k+1)).1
  have hu (k) : AEStronglyMeasurable (U k) P :=
    aestronglyMeasurable_const.sup (((continuous_abs.measurable.comp (rem_meas M h f k)).aestronglyMeasurable).sub (hi k).1)
  have h0 (k ω) : 0 ≤ U k ω := le_max_left ..
  have hg (k) : ∀ᵐ ω ∂P, ‖U k ω‖ ≤ D^2/4+4*D*C := by
    filter_upwards [hw,h.paths] with ω hh hp
    rw [Real.norm_of_nonneg (h0 k ω)]
    exact bound_error hc hD (hh.2 k) (hb hp.2.2.1 hh.1 M k)
  have hu' (k) : Integrable (U k) P := (integrable_const _).mono' (hu k) (hg k)
  have hl : Tendsto (fun k => ∫ ω, U k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence _ hu (integrable_const _) hg ?_
    filter_upwards [hw,h.paths] with ω hh hp
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hlim : Tendsto (fun d : ℝ => d^2/4+4*d*C) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun d : ℝ => d^2/4+4*d*C) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    have hδ : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    obtain ⟨d,hd,hd'⟩ := (hδ.and (hlim.eventually (gt_mem_nhds he))).exists
    filter_upwards [fine f hp.2.2.1 hp.2.1 hp.1 hh.1 M hd] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (h0 k ω)]
    exact (bound_error hc hd.le (hh.2 k) hk).trans_lt hd'
  have hj (k ω) : |residual X q f M k ω| ≤ U k ω + R X q M k ω ^ 2 :=
    sub_le_iff_le_add.mp (le_max_right ..)
  have hint (k) : Integrable (residual X q f M k) P :=
    ((hu' k).add (hi k)).mono' (rem_meas M h f k).aestronglyMeasurable
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hj k ω))
  have htot := hl.add (quadratic_limit M h)
  rw [add_zero] at htot
  refine ⟨hint,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot
    (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_)⟩
  rw [← integral_add (hu' k) (hi k)]
  exact integral_mono (hint k).abs ((hu' k).add (hi k)) (hj k)

#print axioms residual_limit
end Theory05.Walsh.Grid
