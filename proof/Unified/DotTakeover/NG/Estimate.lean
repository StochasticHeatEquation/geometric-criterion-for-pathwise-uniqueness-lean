import Unified.DotTakeover.NG.Taylor
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {d : ℕ} {φ : Vec d → ℝ} {t : ℝ≥0} {Y N : ℝ≥0 → Vec d} {B : ℝ}

def Regular (Y N : ℝ≥0 → Vec d) (B : ℝ) :=
  Continuous N ∧ (∀ r, ‖Y r‖ ≤ B ∧ ‖N r‖ ≤ B) ∧
  ∀ l r, l ≤ r → ‖Y r - (Y l + (N r - N l))‖ ≤ B * ((r:ℝ)-l)

def cost (M : Mesh 0 t) (B : ℝ) (N : ℝ≥0 → Vec d) (k : ℕ) :=
  B * t + ∑ i, M.total (fun l r => (N r i - N l i)^2) k

def totalError (M : Mesh 0 t) (φ : Vec d → ℝ) (Y N : ℝ≥0 → Vec d) (k : ℕ) :=
  M.total (fun l r => defect φ (Y l) (Y r) (N r - N l)) k

theorem estimate (M : Mesh 0 t) (h : ContDiff ℝ 2 φ) (hy : Regular Y N B)
    {η δ : ℝ} (hd : 0 ≤ δ) (hm : Modulus φ B η δ) (k : ℕ)
    (hs : ∀ i ≤ k, size (Y (M.p k i)) (Y (M.p k (i+1)))
      (N (M.p k (i+1)) - N (M.p k i)) ≤ η) :
    |totalError M φ Y N k| ≤ δ * cost M B N k := by
  have et : M.total (fun l r => B * ((r:ℝ)-l)) k = B*t := by
    unfold Mesh.total
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => (M.p k i:ℝ)),M.last,M.start]
    simp
  unfold cost totalError
  rw [← et]
  unfold Mesh.total
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))),← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hr := (M.ends k i h').2.1
  exact (taylor_bound h hm (hy.2.1 _).1 (hs i h')).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hy.2.2 _ _ hr)
      (square_components (N _ - N _))) hd)

theorem all_estimates (M : Mesh 0 t) (h : ContDiff ℝ 2 φ) (hB : 0 ≤ B) :
    ∃ δ, 0 ≤ δ ∧ ∀ Y N, Regular Y N B → ∀ k,
      |totalError M φ Y N k| ≤ δ * cost M B N k := by
  obtain ⟨δ,hd,hm⟩ := coarse h B (6*B) (by positivity)
  refine ⟨δ,hd,fun Y N hy k => estimate M h hy hd hm k (fun i _ => ?_)⟩
  let l := M.p k i
  let r := M.p k (i+1)
  have hv : ‖N r - N l‖ ≤ B+B :=
    (norm_sub_le ..).trans (add_le_add (hy.2.1 _).2 (hy.2.1 _).2)
  have hw : ‖Y r - (Y l + (N r - N l))‖ ≤ B+(B+(B+B)) :=
    (norm_sub_le ..).trans (add_le_add (hy.2.1 _).1
      ((norm_add_le ..).trans (add_le_add (hy.2.1 _).1 hv)))
  exact (add_le_add hv hw).trans (by linarith)

theorem fine_estimates (M : Mesh 0 t) (h : ContDiff ℝ 2 φ) (hB : 0 ≤ B)
    (hy : Regular Y N B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, |totalError M φ Y N k| ≤ δ * cost M B N k := by
  obtain ⟨η,hη,hm⟩ := fine_modulus h B hd
  have hc : ∀ᶠ k in atTop, ∀ j : Fin d, ∀ i ≤ k,
      |N (M.p k (i+1)) j - N (M.p k i) j| < η/2 :=
    eventually_all.mpr fun j => M.small ((continuous_apply j).comp hy.1) (by positivity)
  filter_upwards [hc,M.fine (η/2/(B+1)) (by positivity)] with k hk hf
  apply estimate M h hy hd.le hm
  intro i hi
  let l := M.p k i
  let r := M.p k (i+1)
  have hlr : l ≤ r := (M.ends k i hi).2.1
  have hv : ‖N r - N l‖ ≤ η/2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hk j i hi).le
  have hw : B * ((r:ℝ)-l) ≤ η/2 := by
    have h' : ((r:ℝ)-l) * (B+1) < η/2 := (lt_div_iff₀ (by positivity : 0 < B+1)).mp (hf i hi)
    linarith [NNReal.coe_le_coe.mpr hlr]
  exact (add_le_add hv ((hy.2.2 _ _ hlr).trans hw)).trans (by linarith)

theorem surplus_bound {e δ K w : ℝ} {r : Fin d → ℝ}
    (hd : 0 ≤ δ) (hc : 0 ≤ K) (hw : w ≤ K + ∑ i, r i) (he : |e| ≤ δ*w) :
    max 0 (|e| - ∑ i, (r i)^2) ≤ δ*K + d*(δ^2/4) := by
  refine max_le (by positivity) ?_
  have hsum : (∑ i, δ*r i) ≤ ∑ i, (δ^2/4+(r i)^2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (r i-δ/2)]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hsum
  linarith [he.trans (mul_le_mul_of_nonneg_left hw hd)]

end Unified.NG
