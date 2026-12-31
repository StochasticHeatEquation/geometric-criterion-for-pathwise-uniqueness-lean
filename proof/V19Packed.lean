import V19Tier
import LiteralJoint18

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open L29Rows (IntegerRow)
open L29Dual (IRow Reads Valid drift residualI)
variable {D : List L29Dual.Band} {base : List IntegerRow}
  {n : ℝ → ℝ} {β : ℝ} {r : IRow} {drop : Bool}

/-- Finite information at one ordered reference. The packed 56-bit
    weights are compared in the same order, including repetitions.
    No condition on the density or on a real polynomial occurs here. -/
def eventWords (e : L29Dual.Ref D base) : Prop :=
  ∃ (xs : List ℕ) (data : ℕ),
    (∀ w ∈ xs, ∃ t ∈ base ++ (D.get e.idx).extra, word96 w t) ∧
    ∀ i < 19, Packed.total i xs data =
      ∑ j, (e.pairs.w j : ℤ) * L29Dual.extend
        ((base ++ (D.get e.idx).extra).get (e.pairs.idx j)) i

/-- The weak two-sign projection forgets part of the historical
    payload. Require exactly the original four signed-word checks
    on the actual projected row when using the legacy consumer. -/
def lineWords (l : L18Finite.LineData D base drop r) : Prop :=
  (∃ w, (∀ j < 15, Packed.signed 64 w j = r j) ∧
        ∀ j ∈ [2,3,13,14], Packed.signed 64 w j < 0) ∧
  ∀ e ∈ l.events, eventWords e

theorem expansion_eq {w : ℕ} (h : ∀ j < 15, Packed.signed 64 w j = r j)
    (drop : Bool) (i : ℕ) : Packed.expanded drop w i = drift drop r i := by
  have e : (Packed.expanded drop w i : ℝ) = (drift drop r i : ℝ) := by
    rw [Packed.expansion]
    unfold expand Packed.entry drift
    by_cases hs : Unified.Theory06.slot i < 13
    · rw [h _ (by omega : Unified.Theory06.slot i < 15)]
      split_ifs <;> simp_all
    · simp [hs]
  exact_mod_cast e

theorem affine_congr {a b c d : ℕ} {f g : ℕ → ℤ} (h : ∀ i < 19, f i = g i)
    (t : Packed.Affine a b c d f) : Packed.Affine a b c d g := by
  simp only [Packed.Affine,List.map_cons,List.map_nil,
    h 0 (by decide),
    h 1 (by decide),
    h 2 (by decide),
    h 3 (by decide),
    h 4 (by decide),
    h 5 (by decide),
    h 6 (by decide),
    h 7 (by decide),
    h 8 (by decide),
    h 9 (by decide),
    h 10 (by decide),
    h 11 (by decide),
    h 12 (by decide),
    h 13 (by decide),
    h 14 (by decide),
    h 15 (by decide),
    h 16 (by decide),
    h 17 (by decide),
    h 18 (by decide)] at t ⊢
  exact t

theorem reads_stream {w u v : ℕ} {es : List (L29Dual.Ref D base)}
    (cost : ∀ j < 15, Packed.signed 64 w j = r j)
    (baseok : Valid n β base) (rd : Reads D base drop r u v es)
    (wires : ∀ e ∈ es, eventWords e) :
    Packed.Stream (R7Support.vec n β) drop w u v := by
  induction rd with
  | stop => exact .stop _
  | step e hv eq test _ ih =>
    obtain ⟨xs,data,src,total⟩ := wires e List.mem_cons_self
    refine .next xs data hv (D.get e.idx).hb eq (D.get e.idx).ord ?_ ?_
      (ih fun e' he => wires e' (List.mem_cons_of_mem _ he))
    · intro z hz
      obtain ⟨t,ht,hz'⟩ := src z hz
      exact packed_source hz' baseok (D.get e.idx).valid ht
    · refine affine_congr ?_ test
      intro j hj
      rw [Packed.diff,expansion_eq cost,total j hj,residualI]

theorem legacy_line (baseok : Valid n β base) (l : L18Finite.LineData D base drop r)
    (h : lineWords l) : Packed.RowEvidence (R7Support.vec n β) drop r := by
  obtain ⟨⟨w,eq,sign⟩,events⟩ := h
  exact ⟨w,eq,sign,reads_stream eq baseok l.read events⟩

#print axioms expansion_eq
#print axioms affine_congr
#print axioms reads_stream
#print axioms legacy_line
end V19Row
