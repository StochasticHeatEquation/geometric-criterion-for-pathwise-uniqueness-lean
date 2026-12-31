import Unified.Theory03.AtomicLimits

open MeasureTheory Set Filter SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {η : FiniteMeasure ℝ}
    {b d k γ c C : ℝ}

variable {ρ M L D : ℝ} {J : ι → Set ℝ}

omit [Fintype ι] in
/-- A common time threshold works for every enlarged piece of every window.
The radius constant may be taken to be 4R for difference-survival. -/
theorem enlarged_gap (hρ : 0 < ρ) (L : ℝ)
    (hj : ∀ i, ∀ z ∈ J i, ∀ l, ρ ≤ |x l-z|) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ i y, (∃ z ∈ closure (J i), |z-y| ≤ L * Real.sqrt b) →
      ∀ l, ρ/2 ≤ |x l-y| := by
  have hsmall : ∀ᶠ b in 𝓝[>] (0:ℝ), L * Real.sqrt b < ρ/2 := by
    have h : Tendsto (fun b => L * Real.sqrt b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul L
    exact h.eventually (gt_mem_nhds (half_pos hρ))
  filter_upwards [hsmall] with b hb
  rintro i y ⟨z, hz, hd⟩ l
  have he : closure (J i) ⊆ {z | ρ ≤ |x l-z|} :=
    closure_minimal (fun z h => hj i z h l)
      (isClosed_le continuous_const (continuous_const.sub continuous_id).abs)
  have hl : ρ ≤ |x l-z| := he hz
  have ht := abs_sub_le (x l) y z
  rw [abs_sub_comm y z] at ht
  linarith

/-- Upper bound for the sum over one cover. Here p can be any real power. -/
def gapEnvelope (m : ℕ) (M D d p b : ℝ) : ℝ :=
  M * (1 + b^(-(1/2:ℝ))) *
    (D * b^p * ((m : ℝ) * (Real.sqrt 2 * Real.exp (-(d^2/4)*b⁻¹))))

theorem envelope_decay (m : ℕ) (M D : ℝ) (hd : 0 < d) (p : ℝ) :
    Tendsto (gapEnvelope m M D d p) (𝓝[>] 0) (𝓝 0) := by
  have h := ((gap_exp_decay hd p).add (gap_exp_decay hd (-(1/2:ℝ)+p))).const_mul
    (M * D * (m:ℝ) * Real.sqrt 2)
  rw [zero_add, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  unfold gapEnvelope
  rw [Real.rpow_add hb]
  ring

theorem cover_bound (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hb : 0 < b) (hd : 0 < d) (hD : 0 ≤ D) (p : ℝ) {n : ℕ} (A : Fin n → Set ℝ)
    (hn : (n:ℝ) ≤ M * (1 + b^(-(1/2:ℝ))))
    (ha : ∀ j, ∀ y ∈ A j, ∀ i, d ≤ |x i-y|) :
    0 ≤ ∑ j, D * b^p * gapPair η b (A j) ∧
    ∑ j, D * b^p * gapPair η b (A j) ≤ gapEnvelope (Fintype.card ι) M D d p b := by
  have hp : 0 ≤ D * b^p := by positivity
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg hp (gap_pair_bound hη hb hd (ha j)).1
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (gap_pair_bound hη hb hd (ha j)).2 hp)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

#check enlarged_gap
#print axioms enlarged_gap
#check gapEnvelope
#print axioms gapEnvelope
#check envelope_decay
#print axioms envelope_decay
#check cover_bound
#print axioms cover_bound
end Unified.Theory03.Forward
