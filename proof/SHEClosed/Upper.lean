module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Random sets with a uniform hitting bound

Source: `dimension-upper.tex` and `dimension-upper-proof.tex`, frozen review
207606ebc998357e10d0ac9a09ae1bd40145065b. We use Fatou's lemma at the
critical exponent. Only the costs of the finite covers need to be measurable.
-/

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal NNReal Topology

namespace SHEClosed

noncomputable section

private def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private def center (a : ℝ) (n : ℕ) (i : Fin (n + 1)) := a + i.val / ((n : ℝ) + 1)

private def cell (a : ℝ) (n : ℕ) (i : Fin (n + 1)) :=
  Ioo (center a n i - mesh n) (center a n i + mesh n)

private lemma cell_cover {a x : ℝ} (hx : x ∈ Ico a (a + 1)) (n : ℕ) :
    ∃ i : Fin (n + 1), x ∈ cell a n i := by
  let y := (x - a) * ((n : ℝ) + 1)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hx.1) hn.le
  have hi : ⌊y⌋₊ < n + 1 := by
    rw [Nat.floor_lt hy, Nat.cast_add, Nat.cast_one]
    exact mul_lt_of_lt_one_left hn (by linarith [hx.2])
  refine ⟨⟨⌊y⌋₊, hi⟩, ?_⟩
  have h₁ : (⌊y⌋₊ : ℝ) / (n + 1 : ℝ) ≤ x - a := (div_le_iff₀ hn).mpr (Nat.floor_le hy)
  have h₂ : x - a < ((⌊y⌋₊ : ℝ) + 1) / (n + 1 : ℝ) :=
    (lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one y)
  rw [add_div] at h₂
  change a + (⌊y⌋₊ : ℝ) / (n + 1 : ℝ) - mesh n < x ∧
    x < a + (⌊y⌋₊ : ℝ) / (n + 1 : ℝ) + mesh n
  exact ⟨by linarith [mesh_pos n], by unfold mesh; linarith⟩

private lemma cell_diam (a : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    Metric.ediam (cell a n i) = ENNReal.ofReal (2 * mesh n) := by
  unfold cell
  rw [Real.ediam_Ioo]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Set ℝ} {ρ C r₀ : ℝ}

/-- Expected cost of a single cell at the critical exponent. -/
private lemma hit_cost {E : Set Ω} {r : ℝ} (hr : 0 < r)
    (h : P.real E ≤ C * r ^ (2 * ρ)) :
    ENNReal.ofReal ((2 * r) ^ (1 - 2 * ρ)) * P E ≤
      ENNReal.ofReal (2 ^ (1 - 2 * ρ) * r) * ENNReal.ofReal C := by
  have hp : P E ≤ ENNReal.ofReal (C * r ^ (2 * ρ)) := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P E)] using
      ENNReal.ofReal_le_ofReal h
  refine (mul_le_mul_right hp _).trans_eq ?_
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _), mul_comm (ENNReal.ofReal C),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hr.le,
    mul_assoc ((2 : ℝ) ^ (1 - 2 * ρ)), ← Real.rpow_add hr,
    sub_add_cancel, Real.rpow_one]

private lemma upper_unit (a : ℝ)
    (hmeas : ∀ u v : ℝ, MeasurableSet {ω | (A ω ∩ Ioo u v).Nonempty})
    (hρ : ρ < 1/2) (hr₀ : 0 < r₀)
    (hhit : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      P.real {ω | (A ω ∩ Ioo (x-r) (x+r)).Nonempty} ≤ C * r ^ (2 * ρ)) :
    ∀ᵐ ω ∂P, dimH (A ω ∩ Ico a (a+1)) ≤ ENNReal.ofReal (1 - 2 * ρ) := by
  classical
  let d := 1 - 2 * ρ
  have hd : 0 < d := by unfold d; linarith
  let hit (n : ℕ) (i : Fin (n + 1)) := {ω | (A ω ∩ cell a n i).Nonempty}
  have hm (n : ℕ) (i : Fin (n + 1)) : MeasurableSet (hit n i) := hmeas _ _
  let cost (n : ℕ) (i : Fin (n + 1)) :=
    (hit n i).indicator (fun _ => ENNReal.ofReal ((2 * mesh n) ^ d))
  have hc (n : ℕ) (i : Fin (n + 1)) : Measurable (cost n i) :=
    measurable_const.indicator (hm n i)
  let F (n : ℕ) (ω : Ω) := ∑ i, cost n i ω
  have hF (n : ℕ) : Measurable (F n) := Finset.measurable_fun_sum _ fun i _ => hc n i
  have ht : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ᶠ n in atTop, (∫⁻ ω, F n ω ∂P) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal C := by
    filter_upwards [ht.eventually (ge_mem_nhds hr₀)] with n hn
    unfold F
    rw [lintegral_finsetSum _ (fun i _ => hc n i)]
    calc
      _ ≤ ∑ _i : Fin (n + 1), ENNReal.ofReal (2 ^ d * mesh n) * ENNReal.ofReal C := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold cost
        rw [lintegral_indicator_const (hm n i)]
        exact hit_cost (mesh_pos n) (hhit (center a n i) _ (mesh_pos n) hn)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold mesh
        push_cast
        field_simp
  have hfinite : (∫⁻ ω, liminf (fun n => F n ω) atTop ∂P) < ∞ :=
    (lintegral_liminf_le hF).trans_lt
      ((liminf_le_of_frequently_le' hbound.frequently).trans_lt (by finiteness))
  filter_upwards [ae_lt_top (Measurable.liminf hF) hfinite.ne] with ω hω
  let cover (n : ℕ) (i : Fin (n + 1)) := if ω ∈ hit n i then cell a n i else ∅
  have hcover (n : ℕ) : A ω ∩ Ico a (a+1) ⊆ ⋃ i, cover n i := by
    intro x hx
    obtain ⟨i, hi⟩ := cell_cover hx.2 n
    have hi' : ω ∈ hit n i := ⟨x, hx.1, hi⟩
    exact mem_iUnion.mpr ⟨i, by simpa [cover, hi'] using hi⟩
  have hdiam (n : ℕ) (i : Fin (n+1)) :
      Metric.ediam (cover n i) ≤ ENNReal.ofReal (2 * mesh n) := by
    by_cases hi : ω ∈ hit n i <;> simp [cover, hi, cell_diam]
  have hcost (n : ℕ) (i : Fin (n+1)) : Metric.ediam (cover n i) ^ d = cost n i ω := by
    by_cases hi : ω ∈ hit n i
    · simp only [cover, ite_eq_left hi, cell_diam, cost, indicator_of_mem hi]
      exact ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) (mesh_pos n))
    · simp [cover, hi, cost, ENNReal.zero_rpow_of_pos hd]
  have hzero : Tendsto (fun n => ENNReal.ofReal (2 * mesh n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (ht.const_mul 2)
  have hH := hausdorffMeasure_le_liminf_sum d (A ω ∩ Ico a (a+1)) _ hzero cover
    (.of_forall hdiam) (.of_forall hcover)
  simp_rw [hcost] at hH
  have hdim := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨d, hd.le⟩) (hH.trans_lt hω).ne
  rw [ENNReal.ofReal_eq_coe_nnreal hd.le]
  exact hdim

/-- A uniform small-interval hitting estimate implies an almost sure dimension bound.
The proof in fact only needs the upper constraint on ρ and measurability of the hits. -/
public theorem dimension_upper (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → Set ℝ)
    (_hclosed : ∀ ω, IsClosed (A ω))
    (hmeas : ∀ u v : ℝ, MeasurableSet {ω | (A ω ∩ Ioo u v).Nonempty})
    {ρ C r₀ : ℝ} (_hρ₀ : 0 < ρ) (hρ : ρ < 1/2) (hr₀ : 0 < r₀)
    (hhit : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      P.real {ω | (A ω ∩ Ioo (x-r) (x+r)).Nonempty} ≤ C * r ^ (2 * ρ)) :
    ∀ᵐ ω ∂P, dimH (A ω) ≤ ENNReal.ofReal (1 - 2 * ρ) := by
  filter_upwards [ae_all_iff.mpr (fun z : ℤ => upper_unit z hmeas hρ hr₀ hhit)] with ω hω
  have hsub : A ω ⊆ ⋃ z : ℤ, A ω ∩ Ico (z : ℝ) (z + 1) :=
    fun x hx => mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le hω

end

end SHEClosed
