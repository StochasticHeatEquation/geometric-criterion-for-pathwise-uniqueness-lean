import Unified.DotTakeover.NG.Estimate
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ≥0} {d : ℕ}
    {φ : Vec d → ℝ} {Y N : ℝ≥0 → Ω → Vec d} {B : ℝ}
    {q : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → ℝ}

def coord (N : ℝ≥0 → Ω → Vec d) (i : Fin d) (r : ℝ≥0) (ω : Ω) := N r ω i

def loss (M : Mesh 0 t) (φ : Vec d → ℝ) (Y N : ℝ≥0 → Ω → Vec d) (k : ℕ) (ω : Ω) :=
  totalError M φ (fun r => Y r ω) (fun r => N r ω) k

omit m in
theorem cost_eq (M : Mesh 0 t) (B : ℝ) (N : ℝ≥0 → Ω → Vec d)
    (q : Fin d → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cost M B (fun r => N r ω) k =
    B*t + ∑ i, (R (coord N i) (q i) M k ω + (q i t ω - q i 0 ω)) := by
  unfold cost
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← M.telescope (fun r => q i r ω) k]
  unfold R row err diff coord Mesh.total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem loss_limit (M : Mesh 0 t) (h : ContDiff ℝ 2 φ) (hB : 0 ≤ B)
    (hy : ∀ᵐ ω ∂P, Regular (fun r => Y r ω) (fun r => N r ω) B)
    (hn : ∀ i, Bounded (coord N i) (q i) F P (C i))
    (hme : ∀ k, Integrable (loss M φ Y N k) P) :
    Tendsto (fun k => ∫ ω, loss M φ Y N k ω ∂P) atTop (𝓝 0) := by
  let K : ℝ := B*t + ∑ i, C i
  have hc : 0 ≤ K := add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hn i).pos)
  let r := fun (k : ℕ) (ω : Ω) i => R (coord N i) (q i) M k ω
  let T := fun k ω => ∑ i, (r k ω i)^2
  let U := fun k ω => max 0 (|loss M φ Y N k ω| - T k ω)
  have hw : ∀ᵐ ω ∂P, ∀ k, cost M B (fun v => N v ω) k ≤ K + ∑ i, r k ω i := by
    filter_upwards [ae_all_iff.mpr fun i => (hn i).paths] with ω hh k
    rw [cost_eq M B N q]
    unfold K
    rw [add_assoc,← Finset.sum_add_distrib]
    apply add_le_add le_rfl
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hn i).q0,Pi.zero_apply,sub_zero,add_comm]
    exact add_le_add ((le_abs_self _).trans ((hh i).2.2.2 t).2) le_rfl
  have hi (k i) : Integrable (fun ω => (r k ω i)^2) P :=
    (control (hn i) (M.mono k) (k+1)).1
  have ht (k) : Integrable (T k) P := integrable_finsetSum _ fun i _ => hi k i
  have htl : Tendsto (fun k => ∫ ω, T k ω ∂P) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => quadratic_limit M (hn i))
    simp only [Finset.sum_const_zero] at hl
    exact hl.congr (fun k => (integral_finsetSum _ fun i _ => hi k i).symm)
  have hm (k) : AEStronglyMeasurable (U k) P :=
    aestronglyMeasurable_const.sup ((hme k).abs.1.sub (ht k).1)
  have hu (k ω) : 0 ≤ U k ω := le_max_left ..
  obtain ⟨D,hD,hg⟩ := all_estimates M h hB
  have hb (k) : ∀ᵐ ω ∂P, ‖U k ω‖ ≤ D*K + d*(D^2/4) := by
    filter_upwards [hw,hy] with ω hh hp
    rw [Real.norm_of_nonneg (hu k ω)]
    exact surplus_bound hD hc (hh k) (hg _ _ hp k)
  have hi' (k) : Integrable (U k) P := (integrable_const _).mono' (hm k) (hb k)
  have hul : Tendsto (fun k => ∫ ω, U k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence _ hm (integrable_const _) hb ?_
    filter_upwards [hw,hy] with ω hh hp
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hlim : Tendsto (fun z : ℝ => z*K + d*(z^2/4)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℝ => z*K + d*(z^2/4)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    have hδ : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
    obtain ⟨z,hz,hz'⟩ := (hδ.and (hlim.eventually (gt_mem_nhds he))).exists
    filter_upwards [fine_estimates M h hB hp hz] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hu k ω)]
    exact (surplus_bound hz.le hc (hh k) hk).trans_lt hz'
  have htot := hul.add htl
  rw [add_zero] at htot
  refine squeeze_zero_norm (fun k => ?_) htot
  rw [← integral_add (hi' k) (ht k)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hme k).norm ((hi' k).add (ht k)) fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp (le_max_right ..)

end Unified.NG
