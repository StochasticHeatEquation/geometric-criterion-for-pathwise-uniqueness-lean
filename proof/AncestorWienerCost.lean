import AncestorWienerGrid

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

open Exterior

variable {N n j : ℕ} {t : ℝ≥0} {x y L : ℝ} {w : PathR}

/-- Actual bit strings of length n partition all paths. -/
theorem exists_label (B : ℕ → Set ℝ) (u : ℕ → ℝ≥0) (x : ℝ) (w : PathR) (n : ℕ) :
    ∃ j < 2^n, w ∈ history u x (cells B n j) := by
  induction n with
  | zero => exact ⟨0,by decide,mem_univ _⟩
  | succ n ih =>
    obtain ⟨k,hk,hw⟩ := ih
    rw [pow_succ]
    by_cases h : x + w (u n) ∈ B n
    · refine ⟨2*k,by omega,history_cons.mpr ?_⟩
      rw [show 2*k/2 = k by omega,show 2*k%2 = 0 by omega]
      exact ⟨hw,by simpa [childRegion] using h⟩
    refine ⟨2*k+1,by omega,history_cons.mpr ?_⟩
    rw [show (2*k+1)/2 = k by omega,show (2*k+1)%2 = 1 by omega]
    exact ⟨hw,by simpa [childRegion] using h⟩

def badLabels (N : ℕ) : Finset ℕ :=
  (Finset.range (2^(N-2))).filter (fun j => (N:ℝ)/8 < (outside (N-2) j:ℝ))

@[simp] theorem badLabels_mem :
    j ∈ badLabels N ↔ j < 2^(N-2) ∧ (N:ℝ)/8 < (outside (N-2) j:ℝ) := by
  simp [badLabels]

theorem union_actual (hn : 3 ≤ N) (t : ℝ≥0) (x y L : ℝ) :
    (⋃ j ∈ badLabels N, actual N t y L j x) = Exterior.event (path x) N t y L := by
  apply Set.Subset.antisymm
  · exact iUnion₂_subset fun j hj => actual_subset hn (badLabels_mem.mp hj).2
  rintro w ⟨a,b⟩
  obtain ⟨j,hj,hw⟩ := exists_label (region y L) (clock N t) x w (N-2)
  have eq : N-2+2 = N := by omega
  have hc := count_exact (le_of_eq eq) hw
  rw [eq] at hc
  unfold path at b
  rw [hc] at b
  refine mem_iUnion₂.mpr ⟨j, badLabels_mem.mpr ⟨hj,b⟩,hw,?_⟩
  change x + w (clock N t (N-2)) ∈ Metric.ball y (r N)
  rw [clock_end hn,Metric.mem_ball,Real.dist_eq]
  exact a

theorem exact_sum (hn : 3 ≤ N) (t : ℝ≥0) (x y L : ℝ) :
    ∑ j ∈ badLabels N, Wiener (actual N t y L j x) = Wiener (Exterior.event (path x) N t y L) := by
  have hd : (badLabels N : Set ℕ).PairwiseDisjoint (fun j => actual N t y L j x) :=
    disjoint_labels (fun _ hj => (badLabels_mem.mp hj).1)
  rw [← measure_biUnion_finset hd (fun j _ => measurable_actual N t y L j x),
    union_actual hn]

theorem bad_heat_eq (hn : 3 ≤ N) (t : ℝ≥0) (x y L : ℝ) :
    ∑ j ∈ badLabels N, heatBorel ((t - (h 3).toNNReal : ℝ≥0):ℝ) (test N t y L j) x =
      Wiener (Exterior.event (path x) N t y L) := by
  simp only [heat_actual hn,exact_sum hn]

theorem bad_integral_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 3 ≤ N) (t : ℝ≥0) (y L : ℝ) :
    ∑ j ∈ badLabels N, (∫⁻ z, test N t y L j z ∂diffuse ((t - (h 3).toNNReal : ℝ≥0):ℝ) μ) =
      ∫⁻ x, Wiener (Exterior.event (path x) N t y L) ∂μ := by
  let f := fun j => heatBorel ((t - (h 3).toNNReal : ℝ≥0):ℝ) (test N t y L j)
  have hm : ∀ j ∈ badLabels N, Measurable (f j) :=
    fun j _ => heatBorel_meas _ (measurable_test N t y L j)
  refine Eq.trans ?_ ((lintegral_finsetSum (μ:=μ) (badLabels N) hm).symm.trans
    (lintegral_congr (fun x => bad_heat_eq hn t x y L)))
  exact Finset.sum_congr rfl (fun j _ => diffuse_lintegral _ _ (measurable_test N t y L j))

/-- No loss of a power of two. The estimate holds for every finite start. -/
theorem bad_integral_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 3 ≤ N) (ht : h 3 ≤ (t:ℝ)) (y : ℝ) (hl : 1 < L) :
    ∑ j ∈ badLabels N, (∫⁻ z, test N t y L j z ∂diffuse ((t - (h 3).toNNReal : ℝ≥0):ℝ) μ) ≤
      ENNReal.ofReal (Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)) * μ univ := by
  rw [bad_integral_eq μ hn]
  exact (lintegral_mono (fun x => exterior_cost hn ht hl x y)).trans_eq (lintegral_const _)

theorem subfamily_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 3 ≤ N) (ht : h 3 ≤ (t:ℝ)) (y : ℝ) (hl : 1 < L)
    {J : Finset ℕ} (hj : ∀ j ∈ J, j < 2^(N-2))
    (hb : ∀ j ∈ J, (N:ℝ)/8 < (outside (N-2) j:ℝ)) :
    ∑ j ∈ J, (∫⁻ z, test N t y L j z ∂diffuse ((t - (h 3).toNNReal : ℝ≥0):ℝ) μ) ≤
      ENNReal.ofReal (Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)) * μ univ := by
  refine le_trans ?_ (bad_integral_le μ hn ht y hl)
  exact Finset.sum_le_sum_of_subset (fun j h => badLabels_mem.mpr ⟨hj j h,hb j h⟩)

end Unified.AncestorWiener
