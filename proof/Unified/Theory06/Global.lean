import Unified.Theory06.Terminal

/-! Passage from the local control-test statement to the actual closed domains.
The density enters through its fixed moment vector at the parameter under study.
No continuity of the selected dual event as a function of the point is used. -/
noncomputable section
namespace Unified.Theory06
open Finset

/-- Edge 0 to edge 1 is the cutoff. The next 50 steps reach one half,
then five steps of length 1/10 reach one. -/
def edge : ℕ → ℝ
  | 0 => 0
  | i+1 => if i ≤ 50 then min ((3/2)^i / 2^30) (1/2) else 1/2 + ((i:ℝ)-50)/10

theorem cutoff : edge 1 = 1/2^30 := by norm_num [edge, min_def]

theorem geometric {i : ℕ} (hi : i < 50) :
    edge (i+2) = min (3 * edge (i+1) / 2) (1/2) := by
  have small : (3/2:ℝ)^i / 2^30 ≤ 1/2 := by
    have h : (3/2:ℝ)^i ≤ (3/2:ℝ)^49 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2^30)).mpr (h.trans (by norm_num))
  simp only [edge, ite_eq_left (show i+1 ≤ 50 by omega),
    ite_eq_left (show i ≤ 50 by omega), min_eq_left small]
  rw [pow_succ (3/2 : ℝ) i]
  congr 1
  ring

theorem half_edge : edge 51 = 1/2 := by norm_num [edge, min_def]
theorem last_edge : edge 56 = 1 := by norm_num [edge, min_def]

theorem tenth {i : ℕ} (lo : 51 ≤ i) (hi : i < 56) :
    edge (i+1) = edge i + 1/10 := by
  interval_cases i <;> norm_num [edge, min_def]

theorem normalized {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) :
    ∃ t, UnitPt t ∧ mix t a b = z := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simp [mix, le_antisymm ha (hb.trans h.ge)]⟩
  have hp := sub_pos.mpr h
  refine ⟨(z-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩, ?_⟩
  calc
    _ = a + (z-a)/(b-a)*(b-a) := by unfold mix; ring
    _ = z := by rw [div_mul_cancel₀ _ hp.ne']; ring

private theorem consecutive (n : ℕ) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ edge (n+1)) :
    ∃ k ≤ n, edge k ≤ v ∧ v ≤ edge (k+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,lo,hi⟩
  | succ n ih =>
    by_cases h : v ≤ edge (n+1)
    · obtain ⟨k,hk,l,r⟩ := ih h
      exact ⟨k,by omega,l,r⟩
    · exact ⟨n+1,le_rfl,le_of_not_ge h,hi⟩

theorem panel_cover {v : ℝ} (hv : UnitPt v) :
    ∃ k < 56, ∃ t, UnitPt t ∧ mix t (edge k) (edge (k+1)) = v := by
  obtain ⟨k,hk,l,r⟩ := consecutive 55 hv.1 (by rw [show 55+1 = 56 by rfl,last_edge]; exact hv.2)
  exact ⟨k,by omega,normalized l r⟩

/-- Each cutoff or positive panel is a finite parameter tree. At a leaf the
control-test output is needed only at the given physical point. -/
inductive LocalTests (Y P : Row) (t x β : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
  | leaf {l h a b : ℝ} {A : Tensor} (test : Packed.Replay Y A)
      (major : ∀ u w, UnitPt u → UnitPt w → mix u l h = x → mix w a b = β →
        ∀ j < 15, P (label j) + (if j = 0 then 1/2^28 else 0) ≤ poly A t u w j / 2^38) :
      LocalTests Y P t x β l h a b
  | first {l h a b : ℝ} :
      LocalTests Y P t x β l ((l+h)/2) a b →
      LocalTests Y P t x β ((l+h)/2) h a b → LocalTests Y P t x β l h a b
  | second {l h a b : ℝ} :
      LocalTests Y P t x β l h a ((a+b)/2) →
      LocalTests Y P t x β l h ((a+b)/2) b → LocalTests Y P t x β l h a b

theorem LocalTests.sound {Y P : Row} {t x β J l h a b : ℝ}
    (tree : LocalTests Y P t x β l h a b)
    (hy : Bounds Y) (sq : Y 2 = Y 1 ^ 2) (ht : UnitPt t)
    (hx : 1/3 ≤ x) (hb : β ≤ 1/2) (hp : (2-β)*x + β ≤ 1)
    (sign : (2-β)*x + β ≤ 1 → 0 ≤ J)
    (h5 : P 5 = -2*((2-β)*x)*(119/100)*J)
    (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0)
    (lx : l ≤ x) (xh : x ≤ h) (ab : a ≤ β) (bb : β ≤ b) :
    P 19 < 0 ∧ P 20 < 0 ∧ (∑ i ∈ range 19, P i * Y i) ≤ -(1 / 2^28) := by
  induction tree with
  | leaf test major =>
    obtain ⟨u,hu,eu⟩ := normalized lx xh
    obtain ⟨w,hw,ew⟩ := normalized ab bb
    exact Packed.stream_leaf test hy sq ht hu hw hx hb hp sign h5 omitted
      (major u w hu hw eu ew)
  | @first l h a b _ _ left right =>
    rcases le_total x ((l+h)/2) with hl|hr
    · exact left lx hl ab bb
    · exact right hr xh ab bb
  | @second l h a b _ _ left right =>
    rcases le_total β ((a+b)/2) with hl|hr
    · exact left lx xh ab hl
    · exact right lx xh hr bb

/-- Pointwise dual conclusion on a clipped box, conditional on the support
bounds, the RJ sign, and the decoded leaf tests for the same record. -/
theorem cert_dual {Y P : Row} {v x β J l h a b : ℝ}
    (hy : Bounds Y) (sq : Y 2 = Y 1 ^ 2)
    (hv : UnitPt v) (hx : 1/3 ≤ x) (hb : β ≤ 1/2) (hp : (2-β)*x + β ≤ 1)
    (lx : l ≤ x) (xh : x ≤ h) (ab : a ≤ β) (bb : β ≤ b)
    (sign : (2-β)*x + β ≤ 1 → 0 ≤ J)
    (h5 : P 5 = -2*((2-β)*x)*(119/100)*J)
    (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0)
    (tests : ∀ k < 56, ∀ t, UnitPt t → mix t (edge k) (edge (k+1)) = v →
      LocalTests Y P t x β l h a b) :
    P 19 < 0 ∧ P 20 < 0 ∧ (∑ i ∈ range 19, P i * Y i) ≤ -(1 / 2^28) := by
  obtain ⟨k,hk,t,ht,eq⟩ := panel_cover hv
  exact (tests k hk t ht eq).sound hy sq ht hx hb hp sign h5 omitted lx xh ab bb

#print axioms geometric
#print axioms panel_cover
#print axioms cert_dual
end Unified.Theory06
