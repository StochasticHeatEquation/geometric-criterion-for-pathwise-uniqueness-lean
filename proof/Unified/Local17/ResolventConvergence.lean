import Unified.Local17.ResolventSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
The root test in positive-resolvent-divergence (25b7dffd). The scalar
majorant controls the actual tail in weighted norm, not just each state.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E] {V J : E → ℝ} {P : Kernel E E} {l r A : ℝ}

def resolvent (P : Kernel E E) (J : E → ℝ) (l : ℝ) (x : E) :=
  ∑' n : ℕ, terms P J l n x

theorem scalar_root_test {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hr : Tendsto (fun n : ℕ => w n ^ ((n : ℝ)⁻¹)) atTop (𝓝 r))
    (rp : 0 ≤ r) (hl : r < l) : Summable (fun n => l⁻¹ ^ n * w n) := by
  obtain ⟨s, hs, sl⟩ := exists_between hl
  have sp := rp.trans_lt hs
  have lp := sp.trans sl
  have h := summable_geometric_of_lt_one (div_nonneg sp.le lp.le) ((div_lt_one lp).mpr sl)
  apply h.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (gt_mem_nhds hs)] with n hn he
  have b : w n ≤ s ^ n := by
    rw [← Real.rpow_inv_natCast_pow (hw n) hn.ne']
    exact pow_le_pow_left₀ (Real.rpow_nonneg (hw n) _) he.le n
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw n)), ← inv_mul_eq_div, mul_pow]
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- Transfer a summable majorant to the weighted norm using the tail of
the nonnegative difference between the majorant and the summand. -/
theorem dominated_resolvent [Nonempty E] {w : ℕ → ℝ}
    (hv : ∀ x, 0 < V x) (hj : ∀ x, 0 ≤ J x) (lp : 0 < l) (sw : Summable w)
    (h : ∀ n x, terms P J l n x ≤ w n * V x) :
    WeightedLimit V (sums P J l) (resolvent P J l) ∧
    HasWeightedNorm V (resolvent P J l) (weightedNorm V (resolvent P J l)) := by
  have tp (x) (n) := terms_nonneg (P := P) hj lp n x
  have sf (x) : Summable (fun n => terms P J l n x) :=
    Summable.of_nonneg_of_le (tp x) (fun n => h n x) (sw.mul_right (V x))
  constructor
  · intro ε hp
    have ht : Tendsto (fun n => (∑' k, w k) - ∑ i ∈ Finset.range n, w i) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, w k)).sub
        sw.hasSum.tendsto_sum_nat
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
    intro x
    have hi := (sf x).sum_le_tsum (Finset.range n) (fun i _ => tp x i)
    have he := ((sw.mul_right (V x)).sub (sf x)).sum_le_tsum (Finset.range n)
      (fun i _ => sub_nonneg.mpr (h i x))
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul,
      (sw.mul_right (V x)).tsum_sub (sf x), tsum_mul_right] at he
    unfold sums resolvent
    rw [abs_of_nonpos (sub_nonpos.mpr hi)]
    have hs := mul_le_mul_of_nonneg_right hn.le (hv x).le
    linarith only [he, hs]
  · apply isLUB_ciSup
    refine ⟨∑' k, w k, ?_⟩
    rintro _ ⟨x, rfl⟩
    change |resolvent P J l x| / V x ≤ _
    rw [resolvent, abs_of_nonneg (tsum_nonneg (tp x)), div_le_iff₀ (hv x)]
    exact ((sf x).tsum_le_tsum (fun n => h n x) (sw.mul_right (V x))).trans_eq
      (tsum_mul_right)

theorem iterate_compare (mj : Measurable J) (hj : ∀ x, 0 ≤ J x)
    (iv : ∀ n x, Integrable ((act P)^[n] V) (P x))
    (hA : ∀ x, J x ≤ A * V x) (n : ℕ) :
    ∀ x, (act P)^[n] J x ≤ A * (act P)^[n] V x ∧
      Integrable ((act P)^[n] J) (P x) := by
  suffices b : ∀ x, (act P)^[n] J x ≤ A * (act P)^[n] V x by
    exact fun x => ⟨b x, ((iv n x).const_mul A).mono_nonneg
      (measurable_iterate mj n).aestronglyMeasurable
      (ae_of_all _ (iterate_nonneg hj n)) (ae_of_all _ b)⟩
  induction n with
  | zero => exact hA
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (integral_mono_of_nonneg (ae_of_all _ (iterate_nonneg hj n))
      ((iv n x).const_mul A) (ae_of_all _ ih)).trans_eq (integral_const_mul _ _)

theorem resolvent_convergence [Nonempty E] (hv : ∀ x, 0 < V x) (hj : ∀ x, 0 ≤ J x)
    (hA : 0 ≤ A) (cmp : ∀ n x, (act P)^[n] J x ≤ A * (act P)^[n] V x)
    (hb : ∀ n, HasWeightedNorm V ((act P)^[n] V) (weightedNorm V ((act P)^[n] V)))
    (hr : Tendsto (fun n : ℕ => weightedNorm V ((act P)^[n] V) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 r)) (rp : 0 ≤ r) (hl : r < l) :
    WeightedLimit V (sums P J l) (resolvent P J l) ∧
    HasWeightedNorm V (resolvent P J l) (weightedNorm V (resolvent P J l)) := by
  have lp := rp.trans_lt hl
  have nn (n) : 0 ≤ weightedNorm V ((act P)^[n] V) :=
    Real.iSup_nonneg fun x => div_nonneg (abs_nonneg _) (hv x).le
  have sw := (scalar_root_test nn hr rp hl).mul_left A
  apply dominated_resolvent hv hj lp sw
  intro n x
  have b := (le_abs_self _).trans ((hb n).bound hv x)
  have e := (cmp n x).trans (mul_le_mul_of_nonneg_left b hA)
  unfold terms
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ l⁻¹ ^ n)).trans_eq ?_
  ring

end Unified.Local17
