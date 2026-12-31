import Unified.Local16.AncestorExteriorWeight14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

/-- Finite block grouping of the exact integer labels. -/
theorem sum_blocks (F : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range (n*k), F i) =
    ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range k, F (j*k+l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem div_block (i l b : ℕ) (hl : l < b) : (i*b+l)/b=i := by
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hl),
    Nat.div_eq_of_lt hl,Nat.zero_add]

/-- Exact sum over terminal labels whose current bit is inside. This is
a partition into all actual inside-child descendant blocks. -/
theorem inside_block_sum (c : ℕ → ℝ) (n k : ℕ) :
    (∑ j ∈ Finset.range (2^(n+1+k)), if Unified.AncestorWiener.flag j k then 0 else c j) =
      ∑ p ∈ Finset.range (2^n), ∑ l ∈ Finset.range (2^k), c (2*p*2^k+l) := by
  rw [pow_add,sum_blocks]
  have e : (∑ j ∈ Finset.range (2^(n+1)), ∑ l ∈ Finset.range (2^k),
      if Unified.AncestorWiener.flag (j*2^k+l) k then 0 else c (j*2^k+l)) =
      ∑ j ∈ Finset.range (2^(n+1)), if j%2 != 0 then 0 else ∑ l ∈ Finset.range (2^k), c (j*2^k+l) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : (j%2 != 0) = true
    · rw [if_pos h]
      apply Finset.sum_eq_zero
      intro l hl
      rw [Unified.AncestorWiener.flag,div_block j l (2^k) (Finset.mem_range.mp hl),if_pos h]
    · rw [if_neg h]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Unified.AncestorWiener.flag,div_block j l (2^k) (Finset.mem_range.mp hl),if_neg h]
  rw [e,pow_succ,sum_blocks]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  have he : (j*2)%2 = 0 := by omega
  have ho : (j*2+1)%2 = 1 := by omega
  simp [he,ho,Nat.mul_comm 2 j]

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E}

/-- Actual sum of all final inside labels at an original cut equals the
sum of all actual inside-child terminal charges, by true subtree
conservation. The bit convention is precisely L50's exterior flag. -/
theorem grid_inside_label_sum (hf : Measurable f) (p : FM × FM)
    {N : ℕ} {t : ℝ≥0} (y L ζ m : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n : ℕ) (hn : n < N-2) :
    ∀ᵐ z ∂ρ,
      (∑ j ∈ Finset.range (2^(N-2)),
        if Unified.AncestorWiener.flag j (N-(n+3)) then 0
        else gridCharge p N t y L ζ m init kit (N-2) j z) =
        ∑ j ∈ Finset.range (2^n), gridCharge p N t y L ζ m init kit (n+1) (2*j) z := by
  let k := N-(n+3)
  let M := N-2
  let c := gridCharge p N t y L ζ m init kit
  have hMk : M=n+1+k := by dsimp [M,k]; omega
  have hcons (j : ℕ) : ∀ᵐ z ∂ρ,
      (∑ l ∈ Finset.range (2^k), c M (2*j*2^k+l) z)=c (n+1) (2*j) z := by
    have he := futureCharge_descendants (ρ:=ρ) (P:=ρ) hf (Metric.ball y (Exterior.r N)) ζ m
      (Unified.AncestorWiener.region y L) (fun _ => measurableSet_ball) (gridDur N t)
      (gridRem N t) kit (initHistory_meas hf p (gridStart t)) init.preserving
      (initHistory_indep p (gridStart t) init) M (n+1) (2*j) k
      (fun i hi => gridRem_step i hi) (by omega : n+1+k ≤ M)
    change ∀ᵐ z ∂ρ, (∑ l ∈ Finset.range (2^k), c (n+1+k) (2*j*2^k+l) z)= c (n+1) (2*j) z at he
    rwa [← hMk] at he
  filter_upwards [ae_all_iff.mpr hcons] with z hz
  change (∑ j ∈ Finset.range (2^M),
    if Unified.AncestorWiener.flag j k then 0 else c M j z) = _
  calc
    _ = ∑ j ∈ Finset.range (2^n), ∑ l ∈ Finset.range (2^k), c M (2*j*2^k+l) z := by
      rw [hMk]
      exact inside_block_sum (fun j => c (n+1+k) j z) n k
    _ = _ := Finset.sum_congr rfl fun j _ => hz j

#print axioms sum_blocks
#print axioms div_block
#print axioms inside_block_sum
#print axioms grid_inside_label_sum
end Unified.Local16.Ancestor14
