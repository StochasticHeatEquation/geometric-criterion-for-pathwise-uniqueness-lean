import AncestorWienerRoute

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

open Exterior

/-- Times start at s₃. The extra point after s_N is exactly t. -/
def clock (N : ℕ) (t : ℝ≥0) (n : ℕ) := grid N t (n+3)
def gap (N : ℕ) (t : ℝ≥0) (n : ℕ) := clock N t (n+1) - clock N t n
def region (y L : ℝ) (n : ℕ) := Metric.ball y (L * r (n+3))
def target (N : ℕ) (y : ℝ) := Metric.ball y (r N)

def outside : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j => outside n (j/2) + if j%2 != 0 then 1 else 0

def path (x : ℝ) (s : ℝ≥0) (w : PathR) := x + w s

def actual (N : ℕ) (t : ℝ≥0) (y L : ℝ) (j : ℕ) (x : ℝ) :=
  prescribed (region y L) (clock N t) (target N y) (N-2) j x

def test (N : ℕ) (t : ℝ≥0) (y L : ℝ) (j : ℕ) :=
  routeTest (region y L) (gap N t) (N-2) j ((target N y).indicator 1)

variable {N n j : ℕ} {t : ℝ≥0} {x y L : ℝ} {w : PathR}

theorem clock_gap (N : ℕ) (t : ℝ≥0) (i : ℕ) :
    clock N t i + gap N t i = clock N t (i+1) := by
  have e : clock N t i ≤ clock N t (i+1) := Exterior.mono N t (by omega)
  exact add_tsub_cancel_of_le e

theorem gap_interior (hi : n+3 < N) :
    gap N t n = (t - (h (n+4)).toNNReal) - (t - (h (n+3)).toNNReal) := by
  unfold gap clock grid
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]

theorem gap_last (hn : 3 ≤ N) :
    gap N t (N-3) = t - (t - (h N).toNNReal) := by
  unfold gap clock grid
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show N-3+3 = N by omega]

theorem clock_zero (hn : 3 ≤ N) : clock N t 0 = t - (h 3).toNNReal := by
  exact ite_eq_left hn

theorem clock_end (hn : 3 ≤ N) : clock N t (N-2) = t := by
  unfold clock grid
  rw [ite_eq_right (by omega)]

theorem measurable_test (N : ℕ) (t : ℝ≥0) (y L : ℝ) (j : ℕ) :
    Measurable (test N t y L j) :=
  test_meas (fun _ => measurableSet_ball) measurableSet_ball _ _

theorem measurable_actual (N : ℕ) (t : ℝ≥0) (y L : ℝ) (j : ℕ) (x : ℝ) :
    MeasurableSet (actual N t y L j x) :=
  prescribed_meas (fun _ => measurableSet_ball) measurableSet_ball _ _

theorem heat_actual (hn : 3 ≤ N) (t : ℝ≥0) (y L : ℝ) (j : ℕ) (x : ℝ) :
    heatBorel ((t - (h 3).toNNReal : ℝ≥0):ℝ) (test N t y L j) x =
      Wiener (actual N t y L j x) := by
  rw [← clock_zero hn]
  exact heat_prescribed (clock_gap N t) (fun _ => measurableSet_ball) measurableSet_ball _ _ _

/-- Terminal ball and all prescribed checks under the original canonical Wiener law. -/
theorem diffuse_actual (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 3 ≤ N) (t : ℝ≥0) (y L : ℝ) (j : ℕ) :
    (∫⁻ z, test N t y L j z ∂diffuse ((t - (h 3).toNNReal : ℝ≥0):ℝ) μ) =
      ∫⁻ x, Wiener (actual N t y L j x) ∂μ := by
  rw [← clock_zero hn]
  exact diffuse_prescribed μ (clock_gap N t) (fun _ => measurableSet_ball)
    measurableSet_ball _ _

theorem count_exact (hn : n+2 ≤ N)
    (hw : w ∈ history (clock N t) x (cells (region y L) n j)) :
    ((Finset.Icc 3 (n+2)).filter (fun i =>
      L * r i ≤ |x + w (t - (h i).toNNReal) - y|)).card = outside n j := by
  rw [Finset.card_filter]
  induction n generalizing j with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : (2:ℕ) < 3), Finset.sum_empty, outside]
  | succ n ih =>
    obtain ⟨a,b⟩ := history_cons.mp hw
    have he : clock N t n = t - (h (n+3)).toNNReal := by
      unfold clock grid
      rw [ite_eq_left (by omega)]
    rw [he] at b
    rw [show n.succ+2 = (n+2)+1 by omega, Finset.sum_Icc_succ_top (by omega),
      ih (by omega) a, outside]
    by_cases bit : (j%2 != 0) = true
    · simp only [childRegion,ite_eq_left bit,region,mem_compl_iff,Metric.mem_ball,
        Real.dist_eq,not_lt] at b
      rw [ite_eq_left b,ite_eq_left bit]
    simp only [childRegion,ite_eq_right bit,region,Metric.mem_ball,Real.dist_eq] at b
    rw [ite_eq_right (not_le.mpr b),ite_eq_right bit]

theorem actual_subset (hn : 3 ≤ N) (bad : (N:ℝ)/8 < (outside (N-2) j:ℝ)) :
    actual N t y L j x ⊆ Exterior.event (path x) N t y L := by
  rintro w ⟨hw,ht⟩
  have eq : N-2+2 = N := by omega
  have hc := count_exact (le_of_eq eq) hw
  rw [eq] at hc
  constructor
  · change x + w (clock N t (N-2)) ∈ Metric.ball y (r N) at ht
    rw [clock_end hn,Metric.mem_ball,Real.dist_eq] at ht
    exact ht
  · unfold path
    rw [hc]
    exact bad

theorem brownian_path (x : ℝ) :
    IsBrownianReal (fun u => path x u - path x 0) Wiener := by
  simpa only [zero_add,Pi.sub_def,path,coord,add_sub_add_left_eq_sub] using
    Wiener_brownian.shift 0

theorem exterior_cost (hn : 3 ≤ N) (ht : h 3 ≤ (t:ℝ)) (hl : 1 < L) (x y : ℝ) :
    Wiener (Exterior.event (path x) N t y L) ≤
      ENNReal.ofReal (Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)) := by
  have e := Exterior.ancestor_exterior_cost (path x) (brownian_path x) hn ht y hl
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal e)

end Unified.AncestorWiener
