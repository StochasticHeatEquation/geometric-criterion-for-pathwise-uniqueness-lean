import L14Increment.Feedback
import L14Increment.Scale

/-! A finite layer for the existing stage construction, with the
stable truncation as a literal special case. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

variable {q d A B p : ℝ}

theorem closed_mem (hd : 0 < d) (p : ℝ) (h : q ∈ Icc d 1) : rearrange d p q ∈ Icc d 1 := by
  unfold rearrange
  split
  · rename_i hp
    have pp := hd.trans hp.1
    split
    · rename_i l
      exact ⟨(le_div_iff₀ pp).mpr ((mul_le_of_le_one_right hd.le hp.2.le).trans h.1),
        (div_le_one pp).mpr l⟩
    · rename_i l
      exact ⟨le_max_of_le_left (by linarith),max_le (by linarith [hp.1,h.2])
        ((div_le_one (sub_pos.mpr hp.2)).mpr (by linarith [h.2]))⟩
  exact h

theorem closed_order (ha : 0 < α) (hd : 0 < d) (hb : 0 ≤ B) (l : B ≤ A)
    (hq : q ∈ Icc d 1) : lower α B q ≤ upper α d A B q := by
  by_cases h : d < share α A B
  · have e : rearrange d (share α A B) q = rearrange 0 (share α A B) q ∨ d < q := by
      rcases hq.1.eq_or_lt with eq|h'
      · left
        subst q
        simp [rearrange,h,hd.trans h,h.le]
      exact Or.inr h'
    rcases e with e|e
    · rw [upper,e]
      exact jump_order ha le_rfl hb l ⟨hd.trans_le hq.1,hq.2⟩
    exact jump_order ha hd.le hb l ⟨e,hq.2⟩
  simp only [upper,lower,rearrange,h,false_and,ite_false]
  exact mul_le_mul_of_nonneg_right l (Real.rpow_nonneg (hd.le.trans hq.1) _)

structure Band (a : Stable.Index) (k : ℕ) (α : ℝ) where
  layer : Limit.Layer a k
  lo : ℝ
  hi : ℝ
  scale : ℝ
  pos : 0 < lo
  ord : lo ≤ hi
  nonneg : 0 ≤ scale
  support : layer.S = Icc lo hi
  tag : ∀ z ∈ Icc lo hi, layer.tag z = lower α scale (fraction a.val lo z)

namespace Band

def stable (a : Stable.Index) (hk : 0 < k) : Band a k a.val where
  layer := Limit.truncated a hk
  lo := 1/k
  hi := k
  scale := 1/k
  pos := by positivity
  ord := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_self zero_le_one h).trans h
  nonneg := by positivity
  support := rfl
  tag _ hz := (lower_fraction (zero_lt_one.trans a.property.1) (by positivity)
    ((by positivity : (0:ℝ)<1/k).trans_le hz.1)).symm

variable (J : Band a k α)

def cut := fraction a.val J.lo J.hi

theorem cut_pos : 0 < J.cut := fraction_pos _ J.pos (J.pos.trans_le J.ord)

theorem cut_le : J.cut ≤ 1 := fraction_le (zero_lt_one.trans a.property.1) J.pos J.ord

theorem coord {z : ℝ} (hz : z ∈ Icc J.lo J.hi) :
    fraction a.val J.lo z ∈ Icc J.cut 1 := by
  have pa := zero_lt_one.trans a.property.1
  have h := J.pos.trans_le hz.1
  exact ⟨Real.rpow_le_rpow (div_nonneg J.pos.le (J.pos.trans_le J.ord).le)
    (div_le_div_of_nonneg_left J.pos.le h hz.2) pa.le,fraction_le pa J.pos hz.1⟩

theorem move_in {z : ℝ} (p : ℝ) (hz : z ∈ Icc J.lo J.hi) :
    relabel a J.lo J.hi p z ∈ Icc J.lo J.hi := by
  have pa := zero_lt_one.trans a.property.1
  have r := closed_mem J.cut_pos p (J.coord hz)
  rw [relabel,ite_eq_left hz]
  exact ⟨le_mul_of_one_le_right J.pos.le (tail_one pa (d:=0) le_rfl
    ⟨J.cut_pos.trans_le r.1,r.2⟩),(lower_le_iff pa J.pos
      (J.cut_pos.trans_le r.1) (J.pos.trans_le J.ord)).mpr r.1⟩

theorem stays (z p : ℝ) : relabel a J.lo J.hi p z ∈ J.layer.S ↔ z ∈ J.layer.S := by
  rw [J.support]
  by_cases h : z ∈ Icc J.lo J.hi
  · exact iff_of_true (J.move_in p h) h
  rw [relabel,ite_eq_right h]

theorem tag_move {z : ℝ} (p : ℝ) (hz : z ∈ Icc J.lo J.hi) :
    J.layer.tag (relabel a J.lo J.hi p z) =
      lower α J.scale (rearrange J.cut p (fraction a.val J.lo z)) := by
  have r := closed_mem J.cut_pos p (J.coord hz)
  rw [J.tag _ (J.move_in p hz),relabel,ite_eq_left hz]
  exact congrArg (lower α J.scale)
    (fraction_lower (zero_lt_one.trans a.property.1) J.pos (J.cut_pos.trans_le r.1))

theorem jump (ha : 0 < α) {z : ℝ} (hz : z ∈ Icc J.lo J.hi) (hb : 0 ≤ B) (l : B ≤ A) :
    B * max (J.layer.tag z) 0 ≤
      A * max (J.layer.tag (relabel a J.lo J.hi (share α A B) z)) 0 := by
  have pos (x : ℝ) (hx : x ∈ Icc J.lo J.hi) : 0 ≤ J.layer.tag x :=
    (J.layer.limits x (J.support.symm ▸ hx)).1
  rw [max_eq_left (pos _ hz),max_eq_left (pos _ (J.move_in _ hz)),J.tag _ hz,J.tag_move _ hz]
  have e := mul_le_mul_of_nonneg_left (closed_order ha J.cut_pos hb l (J.coord hz)) J.nonneg
  unfold upper lower at e
  unfold lower
  rwa [mul_left_comm B,mul_left_comm A]

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.closed_order
#print axioms SHEUnified.L14Increment.Band.stable
#print axioms SHEUnified.L14Increment.Band.stays
#print axioms SHEUnified.L14Increment.Band.tag_move
#print axioms SHEUnified.L14Increment.Band.jump
