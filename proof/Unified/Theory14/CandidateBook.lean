import Unified.Theory14.CandidateScan
import Unified.Theory14.StoppedBridge

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open Unified.Theory14.Source Unified.Theory14.Source.Lift
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Finset ℤ} {T : ℝ≥0} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {ω : Ω}

def through (t : ℝ≥0) (w : List Tag) := w.filter fun p => decide (p.2.1 ≤ t)
def lower (b : ℝ) (w : List Tag) := w.filter fun p => decide (p.2.2.2 ≤ b)

open Classical in
/-- A single exceptional set for every height and every time. -/
def book (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (b : ℝ) (ω : Ω) :=
  if Good L T N ω then scan D N b T ω else []

omit m in
theorem Good.mem (h : Good L T N ω) (b : ℝ) (p : Tag) :
    p ∈ book L T N b ω ↔ p ∈ candidates D N ω b T := by
  classical
  rw [book,ite_eq_left h]
  exact (h.spec b T).2 p

omit m in
theorem ordered_book (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (b : ℝ) (ω : Ω) :
    Ordered (book L T N b ω) := by
  classical
  unfold book
  split
  · next h => exact (h.spec b T).1
  · exact List.Pairwise.nil

omit m in
theorem Good.prefix (h : Good L T N ω) (b : ℝ) (t : ℝ≥0) :
    through t (book L T N b ω) = scan D N b (min t T) ω := by
  apply Ordered.unique (List.Pairwise.filter _ (ordered_book L T N b ω)) (h.spec b _).1
  intro p
  simp only [List.mem_filter,decide_eq_true_eq,h.mem,(h.spec b _).2,
    candidates,window,past,mem_ofPred_eq,mem_inter_iff,le_min_iff]
  tauto

omit m in
theorem lower_eq (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw)
    {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    book L T N a ω = lower a (book L T N b ω) := by
  classical
  by_cases h : Good L T N ω
  · apply Ordered.unique (ordered_book L T N a ω) (List.Pairwise.filter _ (ordered_book L T N b ω))
    intro p
    simp only [List.mem_filter,decide_eq_true_eq,h.mem,candidates,window,
      Events.box,mem_ofPred_eq,mem_inter_iff]
    exact ⟨fun ⟨i,⟨⟨hp,ha⟩,ht⟩,hs⟩ => ⟨⟨i,⟨⟨hp,ha.trans hab⟩,ht⟩,hs⟩,ha⟩,
      fun ⟨⟨i,⟨⟨hp,_⟩,ht⟩,hs⟩,ha⟩ => ⟨i,⟨⟨hp,ha⟩,ht⟩,hs⟩⟩
  · simp [book,h,lower]

structure History (F : Filtration ℝ≥0 m) (W : Ω → List Tag) : Prop where
  sorted : ∀ ω, Ordered (W ω)
  past : ∀ t, Measurable[F t] (fun ω => through t (W ω))
  total : Measurable[⨆ t, F t] W

theorem history_book [F.IsComplete P] (H : SitePRM P L T N)
    (ha : ∀ (i : ↥D) t, Measurable[F t] (fun ω => (N i.val ω).restrict (past t)))
    (b : ℝ) : History F (book L T N b) := by
  refine ⟨ordered_book L T N b,?_,?_⟩
  · intro t A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
      (F.mono (min_le_left t T) _ (scan_past ha b (min t T) hA))
    filter_upwards [good_ae H] with ω h
    simp only [mem_preimage,h.prefix]
  · suffices hm : Measurable[F T] (book L T N b) from hm.mono (le_iSup F T) le_rfl
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (scan_past ha b T hA)
    filter_upwards [good_ae H] with ω h
    simp [book,h]

def cap (L : Model D) (R : ℝ) := L.l * (R / L.l) ^ L.α

theorem cap_mono (L : Model D) {R S : ℝ} (hR : 0 ≤ R) (h : R ≤ S) :
    cap L R ≤ cap L S :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hR L.hl.le)
    (div_le_div_of_nonneg_right h L.hl.le) (zero_le_one.trans L.hα.le)) L.hl.le

theorem rate_bound (L : Model D) {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∈ D, 0 ≤ x i) (hm : mass L x ≤ R) (i : ℤ) (hi : i ∈ D) :
    L.l * L.e i * x i ^ L.α ≤ cap L R := by
  have h : x i ≤ R / L.l := (le_div_iff₀ L.hl).mpr (by
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum hx hi) L.hl.le) hm)
  have he : L.e i ≤ 1 := by rcases L.binary i hi with e | e <;> simp [e]
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left he L.hl.le)
    (Real.rpow_le_rpow (hx i hi) h (zero_le_one.trans L.hα.le))
    (Real.rpow_nonneg (hx i hi) _) L.hl.le

end Unified.Theory14.Candidates
