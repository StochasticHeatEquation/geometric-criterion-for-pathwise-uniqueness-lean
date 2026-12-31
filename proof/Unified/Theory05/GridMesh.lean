import Unified.Theory05.GridRow

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

structure Mesh (s t : ℝ≥0) where
  p : ℕ → ℕ → ℝ≥0
  start : ∀ k, p k 0 = s
  last : ∀ k, p k (k+1) = t
  mono : ∀ k, Monotone (p k)
  fine : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i ≤ k, (p k (i+1):ℝ) - p k i < δ

def mesh (hst : s ≤ t) : Mesh s t where
  p k i := ⟨(s:ℝ) + ((t:ℝ)-s) * i / (k+1:ℝ), by
    have hd := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    positivity⟩
  start k := by
    ext
    change (s:ℝ) + ((t:ℝ)-s) * ((0:ℕ):ℝ) / (k+1:ℝ) = s
    simp
  last k := by
    ext
    change (s:ℝ) + ((t:ℝ)-s) * ((k+1:ℕ):ℝ) / (k+1:ℝ) = t
    push_cast
    field_simp
    ring
  mono _ _ _ h := NNReal.coe_le_coe.mp (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))) (by positivity)))
  fine δ hδ := by
    obtain ⟨N,hN⟩ := exists_nat_gt (((t:ℝ)-s)/δ)
    filter_upwards [eventually_ge_atTop N] with k hk i _
    change (s:ℝ) + ((t:ℝ)-s) * ((i+1:ℕ):ℝ) / (k+1:ℝ) - ((s:ℝ) + ((t:ℝ)-s) * i / (k+1:ℝ)) < δ
    push_cast
    rw [add_sub_add_left_eq_sub,← sub_div,div_lt_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith

namespace Mesh
variable (M : Mesh s t)
def total (f : ℝ≥0 → ℝ≥0 → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), f (M.p k i) (M.p k (i+1))

include M in
theorem order : s ≤ t := (M.start 0).symm.trans_le ((M.mono 0 (Nat.zero_le _)).trans_eq (M.last 0))

theorem ends (k i : ℕ) (hi : i ≤ k) :
    s ≤ M.p k i ∧ M.p k i ≤ M.p k (i+1) ∧ M.p k (i+1) ≤ t :=
  ⟨(M.start k).symm.trans_le (M.mono k (Nat.zero_le i)),M.mono k (Nat.le_succ i),
    (M.mono k (Nat.succ_le_succ hi)).trans_eq (M.last k)⟩

theorem telescope (f : ℝ≥0 → ℝ) (k : ℕ) :
    M.total (fun a b => f b - f a) k = f t - f s := by
  unfold total
  rw [Finset.sum_range_sub (fun i => f (M.p k i)),M.start,M.last]

theorem osc {g : ℝ≥0 → ℝ} (hc : Continuous g) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ i ≤ k, ∀ r ∈ Icc (M.p k i) (M.p k (i+1)),
      |g r - g (M.p k i)| < δ := by
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn (s := Icc s t))) δ hd
  filter_upwards [M.fine η hη] with k hk i hi r hr
  obtain ⟨h1,h2,h3⟩ := M.ends k i hi
  rw [← Real.dist_eq]
  apply hu r ⟨h1.trans hr.1,hr.2.trans h3⟩ _ ⟨h1,h2.trans h3⟩
  change dist (r:ℝ) (M.p k i:ℝ) < η
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1))]
  exact (sub_le_sub (NNReal.coe_le_coe.mpr hr.2) le_rfl).trans_lt (hk i hi)

theorem small {g : ℝ≥0 → ℝ} (hc : Continuous g) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ i ≤ k, |g (M.p k (i+1)) - g (M.p k i)| < δ := by
  filter_upwards [M.osc hc hd] with k hk i hi
  exact hk i hi _ ⟨(M.ends k i hi).2.1,le_rfl⟩

end Mesh
end Theory05.Walsh.Grid
