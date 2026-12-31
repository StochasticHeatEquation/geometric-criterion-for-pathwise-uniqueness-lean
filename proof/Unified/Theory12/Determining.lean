import Unified.Theory12.Joint
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open TopologicalSpace

def probeFun (M k j : ℕ) (x : ℝ) :=
  max (-(M:ℝ)) (min (M:ℝ) (min ((denseSeq C(ℝ, ℝ) j) x - 1 / (k+1:ℝ)) (k - |x|)))

theorem probe_bound (M k j : ℕ) (x : ℝ) : ‖probeFun M k j x‖ ≤ (M:ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg (α := ℝ) M)]) (min_le_left _ _)⟩

def probe (i : ℕ × ℕ × ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (probeFun i.1 i.2.1 i.2.2)
    (by unfold probeFun; fun_prop) i.1 (probe_bound _ _ _)

theorem approximate_compact (g : ℝ →ᵇ ℝ) (M k : ℕ) :
    ∃ j, ∀ x : ℝ, |x| ≤ (k:ℝ) + M →
      |g x - denseSeq C(ℝ, ℝ) j x| < 1 / (k+1:ℝ) := by
  let f : C(ℝ, ℝ) := ⟨g,g.continuous⟩
  let K := Set.Icc (-((k:ℝ) + M)) ((k:ℝ) + M)
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (show Tendsto id (𝓝 f) (𝓝 f) from tendsto_id) K isCompact_Icc
  have h' := Metric.tendstoUniformlyOn_iff.mp h (1 / (k+1:ℝ)) (by positivity)
  obtain ⟨j,hj⟩ := (denseRange_denseSeq C(ℝ, ℝ)).mem_nhds h'
  refine ⟨j, fun x hx => ?_⟩
  have hh := hj x (abs_le.mp hx)
  rw [Real.dist_eq] at hh
  exact hh

theorem approximate_below (g : ℝ →ᵇ ℝ) :
    ∃ i : ℕ → ℕ × ℕ × ℕ, (∀ k x, probe (i k) x ≤ g x) ∧
      ∀ ν : FiniteMeasure ℝ, Tendsto (fun k => observe (probe (i k)) ν) atTop (𝓝 (observe g ν)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ‖g‖
  choose j hj using approximate_compact g M
  have hb (x : ℝ) : -(M:ℝ) ≤ g x ∧ g x ≤ (M:ℝ) := by
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (g.norm_coe_le_norm x).trans hM.le
  let i (k : ℕ) := (M,k,j k)
  have hu (k : ℕ) (x : ℝ) : probe (i k) x ≤ g x := by
    change probeFun M k (j k) x ≤ g x
    refine max_le (hb x).1 (min_le_of_right_le ?_)
    by_cases hx : |x| ≤ (k:ℝ)+M
    · exact min_le_of_left_le (by linarith [(abs_lt.mp (hj k x hx)).1])
    · exact min_le_of_right_le (by linarith [(hb x).1])
  refine ⟨i,hu, fun ν => ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (M:ℝ))
    (Eventually.of_forall fun k => (probe (i k)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun k => ae_of_all _ (probe_bound M k (j k))) (integrable_const _)
    (ae_of_all _ fun x => ?_)
  have hl := (tendsto_const_nhds (x := g x)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rw [mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun k => hu k x)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|x| + M))]
    with k hk
  change g x - 2 * (1 / ((k:ℝ)+1)) ≤ probeFun M k (j k) x
  have ha := (abs_lt.mp (hj k x (by linarith [(Nat.cast_nonneg (α := ℝ) M)]))).2
  have hp : 0 < 1 / ((k:ℝ)+1) := by positivity
  exact le_max_of_le_right (le_min (by linarith [(hb x).2])
    (le_min (by linarith) (by linarith [(hb x).2])))

theorem observe_mono {f g : ℝ →ᵇ ℝ} (h : ∀ x, f x ≤ g x) (ν : FiniteMeasure ℝ) :
    observe f ν ≤ observe g ν := by
  have hi (b : ℝ →ᵇ ℝ) : Integrable b (ν : Measure ℝ) :=
    (integrable_const ‖b‖).mono' b.continuous.aestronglyMeasurable
      (ae_of_all _ b.norm_coe_le_norm)
  exact integral_mono (hi f) (hi g) h

theorem probe_weak {ν : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (h : ∀ i, Tendsto (fun n => observe (probe i) (ν n)) atTop (𝓝 (observe (probe i) μ))) :
    Tendsto ν atTop (𝓝 μ) := by
  have lower (g : ℝ →ᵇ ℝ) (r : ℝ) (hr : r < observe g μ) :
      ∀ᶠ n in atTop, r < observe g (ν n) := by
    obtain ⟨i,hh,hl⟩ := approximate_below g
    obtain ⟨k,hk⟩ := ((hl μ).eventually (lt_mem_nhds hr)).exists
    filter_upwards [(h (i k)).eventually (lt_mem_nhds hk)] with n hn
    exact lt_of_lt_of_le hn (observe_mono (hh k) _)
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  refine tendsto_order.mpr ⟨lower g, fun r hr => ?_⟩
  have he (ν : FiniteMeasure ℝ) : observe (-g) ν = -observe g ν := by
    unfold observe
    exact integral_neg _
  have hu := lower (-g) (-r) (by rw [he]; exact neg_lt_neg hr)
  filter_upwards [hu] with n hn
  rw [he, neg_lt_neg_iff] at hn
  exact hn

end Unified.Theory12
