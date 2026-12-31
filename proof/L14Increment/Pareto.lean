import L14Increment.Rearrange

/-! The common branch makes the actual jumps equal. On its complement
the lower jump costs at most one upper cutoff unit, uniformly even for
ratios near zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

def share (α A B : ℝ) := (B/A)^α
def tail (α q : ℝ) := q^(-α⁻¹)

def upper (α d A B q : ℝ) := A * tail α (rearrange d (share α A B) q)
def lower (α B q : ℝ) := B * tail α q

theorem upper_meas {E : Type*} [MeasurableSpace E] {a b r : E → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hr : Measurable r) (α d : ℝ) :
    Measurable (fun e => upper α d (a e) (b e) (r e)) :=
  ha.mul ((rearrange_meas d ((hb.div ha).pow_const α) hr).pow_const _)

theorem upper_map (hd : 0 ≤ d) (α A B : ℝ) :
    (quantiles d).map (upper α d A B) = (quantiles d).map (lower α A) := by
  have e := preserve hd (share α A B)
  change (quantiles d).map (lower α A ∘ rearrange d (share α A B)) = _
  rw [← Measure.map_map (by unfold lower tail; fun_prop) e.measurable,e.map_eq]

theorem share_lt (ha : 0 < α) (hb : 0 ≤ B) (l : B < A) : share α A B < 1 :=
  Real.rpow_lt_one (div_nonneg hb (hb.trans_lt l).le) ((div_lt_one (hb.trans_lt l)).mpr l) ha

theorem match_jump (ha : 0 < α) (hd : 0 ≤ d) (hb : 0 ≤ B) (l : B < A)
    (hq : q ∈ Ioc d 1) (h : q ≤ share α A B) :
    upper α d A B q = lower α B q := by
  have pa := hb.trans_lt l
  have pp := hq.1.trans_le h
  have pos := hd.trans_lt pp
  have m : share α A B ^ α⁻¹ = B/A :=
    Real.rpow_rpow_inv (div_nonneg hb pa.le) ha.ne'
  rw [upper,lower,rearrange,ite_eq_left ⟨pp,share_lt ha hb l⟩,ite_eq_left h,tail,
    Real.div_rpow (hd.trans hq.1.le) pos.le,Real.rpow_neg pos.le,m,div_inv_eq_mul,tail]
  field_simp

theorem small_jump (ha : 0 < α) (hd : 0 ≤ d) (hb : 0 ≤ B) (l : B < A)
    (hq : q ∈ Ioc d 1) (h : share α A B ≤ q) :
    lower α B q ≤ A := by
  have pa := hb.trans_lt l
  have pq := hd.trans_lt hq.1
  have e : B/A ≤ q ^ α⁻¹ := by
    have m : share α A B ^ α⁻¹ = B/A :=
      Real.rpow_rpow_inv (div_nonneg hb pa.le) ha.ne'
    exact m.symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hb pa.le) _)
      h (by positivity))
  rw [lower,tail,Real.rpow_neg pq.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (div_le_iff₀' pa).mp e

theorem tail_one (ha : 0 < α) (hd : 0 ≤ d) (hq : q ∈ Ioc d 1) : 1 ≤ tail α q := by
  simpa [tail] using Real.rpow_le_rpow_of_nonpos (hd.trans_lt hq.1) hq.2
    (neg_nonpos.mpr (inv_nonneg.mpr ha.le))

theorem split_jump (ha : 0 < α) (hd : 0 ≤ d) (hb : 0 ≤ B) (l : B ≤ A)
    (hq : q ∈ Ioc d 1) :
    0 ≤ lower α B q ∧ A ≤ upper α d A B q ∧
    (upper α d A B q = lower α B q ∨ lower α B q ≤ A) := by
  refine ⟨mul_nonneg hb (Real.rpow_nonneg (hd.trans hq.1.le) _),
    le_mul_of_one_le_right (hb.trans l)
      (tail_one ha hd (rearrange_mem hd (share α A B) hq)),?_⟩
  rcases l.eq_or_lt with le|le
  · subst B
    left
    rcases hb.eq_or_lt with e|e
    · simp [upper,lower,← e]
    · simp [upper,lower,share,div_self e.ne',rearrange]
  exact (le_total q (share α A B)).imp (match_jump ha hd hb le hq) (small_jump ha hd hb le hq)

theorem jump_order (ha : 0 < α) (hd : 0 ≤ d) (hb : 0 ≤ B) (l : B ≤ A)
    (hq : q ∈ Ioc d 1) : lower α B q ≤ upper α d A B q := by
  obtain ⟨_,hu,e|e⟩ := split_jump ha hd hb l hq
  · exact e.ge
  · exact e.trans hu

theorem cross_bound (ha : 0 < α) (hd : 0 ≤ d) (hb : 0 ≤ B) (l : B ≤ A)
    (hq : q ∈ Ioc d 1) :
    lower α B q * (upper α d A B q - lower α B q) ≤ A * upper α d A B q := by
  obtain ⟨hn,hu,e|e⟩ := split_jump ha hd hb l hq
  · rw [e,sub_self,mul_zero]
    exact mul_nonneg (hb.trans l) hn
  · exact mul_le_mul e (sub_le_self _ hn) (sub_nonneg.mpr (e.trans hu)) (hb.trans l)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.upper_meas
#print axioms SHEUnified.L14Increment.upper_map
#print axioms SHEUnified.L14Increment.match_jump
#print axioms SHEUnified.L14Increment.small_jump
#print axioms SHEUnified.L14Increment.split_jump
#print axioms SHEUnified.L14Increment.jump_order
#print axioms SHEUnified.L14Increment.cross_bound
