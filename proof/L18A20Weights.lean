import L18A20Band
import L18A20Port

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


/- Part 3. Keep Fin indices for row data. No value of a word at or above
   coordinate 15 is required to agree with a zero-extended tensor. -/
open Unified.Theory06

def sameCost (z : ℕ) (R : L29Dual.IRow) : Prop :=
  ∀ j < 15, Literal.component z j = R j

theorem old_sign {z : ℕ} {R : L29Dual.IRow} (c : sameCost z R)
    (h : Dual.Strict z) : ∀ j ∈ [2,3,13,14], R j < 0 := by
  intro j hj
  have hj' : j < 15 := by simp at hj; omega
  rw [← c j hj']
  exact h j hj

theorem expand_eq {z : ℕ} {R : L29Dual.IRow} (c : sameCost z R) (d : Bool) (i : ℕ) :
    L29Dual.drift d R i = Literal.expand d z i := by
  by_cases hi : i < 15
  · interval_cases i <;> cases d <;>
      norm_num [L29Dual.drift, slot, Literal.expand] <;> exact (c _ (by decide)).symm
  · simp only [Literal.expand, L29Dual.drift, slot, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

def extRows (d : Data) (m : Joint104.Band) := base d ++ extra m

theorem combined_at (d : Data) (m : Joint104.Band) (k : ℕ) :
    (extRows d m)[k]? = (combined d m k).map asRow := by
  by_cases h : k < d.base
  · rw [extRows, List.getElem?_append_left (by simpa using h)]
    simp [base, combined, h]
  · rw [extRows, List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp [combined, extra, h]

theorem usable {d m w} (h : Dual.VerifiedWeight d m w) :
    0 < w.2 ∧ w.1 < (extRows d m).length := by
  obtain ⟨hp,v,hv,_⟩ := h
  have eq := combined_at d m w.1
  rw [hv, Option.map_some] at eq
  exact ⟨hp,(List.getElem?_eq_some_iff.mp eq).choose⟩

def term (d : Data) (m : Joint104.Band) (i : ℕ) (w : Pair) : ℤ :=
  (w.2:ℤ) * L29Dual.extend (asRow
    ((combined d m w.1).getD (Vector.replicate 19 0))) i

theorem term_at {d m w} (hw : Dual.VerifiedWeight d m w)
    (i : ℕ) (h : w.1 < (extRows d m).length) :
    (w.2:ℤ) * L29Dual.extend ((extRows d m).get ⟨w.1,h⟩) i = term d m i w := by
  obtain ⟨_,v,hv,_⟩ := hw
  have eq := combined_at d m w.1
  rw [hv, Option.map_some, List.getElem?_eq_getElem h] at eq
  rw [List.get_eq_getElem, Option.some.inj eq, term, hv]
  rfl

theorem term_sum (d : Data) (m : Joint104.Band) (i : ℕ) (ps : List Pair) :
    (ps.map (term d m i)).sum =
      if h : i < 19 then Dual.actual d m ⟨i,h⟩ ps else 0 := by
  induction ps with
  | nil => simp [Dual.actual]
  | cons w ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hi : i < 19 <;>
      simp [hi, term, L29Dual.extend, asRow, Dual.actual]

def oldPairs (d : Data) (m : Joint104.Band) (ps : List Pair)
    (ok : ∀ w ∈ ps, Dual.VerifiedWeight d m w) : L29Dual.Pairs (extRows d m) :=
  occurrences _ ps (fun w hw => usable (ok w hw))

theorem residual_eq {d : Data} {m : Joint104.Band} {z : ℕ} {R : L29Dual.IRow}
    (c : sameCost z R) (drop : Bool) (ps : List Pair)
    (ok : ∀ w ∈ ps, Dual.VerifiedWeight d m w) :
    L29Dual.residualI (L29Dual.drift drop R) (oldPairs d m ps ok) =
      Dual.Difference d m drop z ps := by
  funext i
  unfold oldPairs
  rw [occurrences_residual _ _ _ _ (term d m i) i
        (fun w hw => term_at (ok w hw) i), term_sum, expand_eq c]
  rfl

/-- Eliminate one actual occurrence of tag 8, using A.residuals on that
    address, not an existential interval with reordered support. -/
theorem old_step (a : Evidence) (d : Data) (hd : d ∈ payload.data)
    (p : ℕ) (v : Dual.Visit) (hv : (Dual.visits d)[p]? = some v)
    (h8 : v.event.tag = 8) (z : ℕ) (drop : Bool) (R : L29Dual.IRow)
    (c : sameCost z R) (code : List Dual.Instr)
    (before : Dual.before (Dual.base d.box) d ((Dual.visits d).take p)
      (Dual.script (Dual.leaves d.box)) none = some (code,some (drop,z)))
    (m : Joint104.Band) (loc : payload.bands[v.event.arg]? = some m) :
    Dual.Strict z ∧ ∃ ok : ∀ w ∈ v.event.pairs, Dual.VerifiedWeight d m w,
      Packed.Affine m.a m.b m.c m.d
        (L29Dual.residualI (L29Dual.drift drop R) (oldPairs d m v.event.pairs ok)) := by
  obtain ⟨code',drop',z',m',reach,sg,get,_,weights,eq,aff,_,_⟩ :=
    a.residuals d hd p v hv h8
  rw [before] at reach
  rw [loc] at get
  obtain ⟨rfl,rfl,rfl⟩ : code = code' ∧ drop = drop' ∧ z = z' := by simpa using reach
  cases Option.some.inj get
  refine ⟨sg,weights,?_⟩
  rw [residual_eq c, eq]
  exact aff

#print axioms old_sign
#print axioms expand_eq
#print axioms combined_at
#print axioms usable
#print axioms term_at
#print axioms term_sum
#print axioms residual_eq
#print axioms old_step
end L18Link19
end
