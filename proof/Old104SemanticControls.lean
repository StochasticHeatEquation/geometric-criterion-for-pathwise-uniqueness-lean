import V19Matrix
import Unified.R7.SupportAll

noncomputable section
namespace Old104Semantic
open CertStream CertConversion CertTree CertDisc CertLiteral CertBoxes CertOrdered
open Unified.Theory06 Unified.Local19 SHEUnified.R1 CertPaper CertBatch CertZero
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {n : ℕ} {α : Type} {D : TableArray ℤ}

/-- Exact net from a scalar producer, rather than a prescribed matrix witness. -/
structure ScalarRootTests (p : LocalBox (box n)) (D : TableArray ℤ)
    (trees : Panels → Branch α) : Prop where
  zero : ∃ T : Net, check (p.U.n-1) (p.V.n-1) T (trees none) ∧
    ∀ j < 15, CertApply.Upper p.U p.V (M (box n)) (allowance (box n) j) j T
      (fun _ => convert2 p.U p.V
        (fun a l => CertStream.row (box n) j 0 (p.U.point a) (p.V.point l)))
  positive : ∀ r : Fin 55, ∃ T : Net, check (p.U.n-1) (p.V.n-1) T (trees (some r)) ∧
    ∀ j < 15, CertApply.Upper p.U p.V (M (box n)) 0 j T
      (convert3 (positivePanel r) p.U p.V (samples (box n) D j r p.U p.V))

theorem checked_packet {p : LocalBox (box n)} {trees : Panels → Branch α}
    (h : ScalarRootTests p D trees) (q : Panels) :
    ∃ T, check (p.U.n-1) (p.V.n-1) T (trees q) := by
  cases q with
  | none =>
    obtain ⟨T, ht, _⟩ := h.zero
    exact ⟨T,ht⟩
  | some r =>
    obtain ⟨T, ht, _⟩ := h.positive r
    exact ⟨T,ht⟩

/-- All original finite nodes, actual table and old scalar-majorized net
    suffice for the unchanged analytic majorant, including v=0. -/
theorem controls_scalar (hn : n < 35) (p : LocalBox (box n))
    (test : MatrixPass D) (trees : Panels → Branch α)
    (hc : ScalarRootTests p D trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (q : Panels) {v : ℝ}
    (hv : v ∈ rangeV q) :
    (∃ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w) ∧
    ∀ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w →
      ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        poly A (unitV q v) u w j / 2^38 := by
  refine ⟨CertOrdered.cover p (trees q) h, ?_⟩
  intro A u w leaf j hj
  have hx := ((CertDisc.mem p).mpr h).1
  have hb := ((CertDisc.mem p).mpr h).2
  have hX := (CertOrdered.index p).1
  have hY := (CertOrdered.index p).2
  cases q with
  | none =>
    obtain ⟨T, ht, hs⟩ := hc.zero
    let W := fun _ : ℕ => convert2 p.U p.V
      (fun a l => CertStream.row (box n) j 0 (p.U.point a) (p.V.point l))
    have hv' : UnitPt (v*2^30) := ⟨mul_nonneg hv.1 (by positivity),by linarith [hv.2]⟩
    refine guarded_leaf hX hY hj hv' (unit_mem hx) (unit_mem hb) leaf (CertStream.sound (CertOrdered.read ht))
      p.U p.V _ _ W W ?_ (fun _ _ _ _ _ _ => le_rfl) (hs j hj).ok
    unfold W CertTree.fit
    rw [constant,convert2_eval]
    exact envelope_zero n hn hj (resolved hj (close hn p j hj)) hx hb hv.1 hv.2
  | some r =>
    obtain ⟨T, ht, hs⟩ := hc.positive r
    let W := convert3 (positivePanel r) p.U p.V (samples (box n) D j r p.U p.V)
    refine guarded_leaf hX hY hj (unit_mem hv) (unit_mem hx) (unit_mem hb) leaf (CertStream.sound (CertOrdered.read ht))
      p.U p.V _ 0 W W ?_ (fun _ _ _ _ _ _ => le_rfl) (hs j hj).ok
    unfold W
    erw [convert3_eval (positivePanel r) p.U p.V (samples (box n) D j r p.U p.V) v x β rfl,zero_add]
    exact envelope_actual_matrix19 (box n) hj (resolved hj (close hn p j hj)) test r hx hb hv

open Unified.Theory02 L29Rows
/-- Exact original scaled integer row inequality yields the ordinary common
    positive multiplier; castRow does not change the integer scale. -/
theorem scaled_to_accepted (r : L29Rows.IntegerRow) (m : Unified.Theory02.Row) (den : ℕ) (s : ℤ)
    (num : Fin 19 → ℤ) (hd : 0 < den) (hs : 0 < s)
    (eq : ∀ i, m i = (num i : ℝ) / den)
    (bound : ∀ i, r i * (den : ℤ) ≤ s * num i) :
    Accepted (castRow r) m := by
  refine ⟨(s : ℝ), by exact_mod_cast hs, ?_⟩
  intro i
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  have hb : (r i : ℝ) * den ≤ (s : ℝ) * num i := by exact_mod_cast bound i
  simp only [castRow,eq]
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hd').mpr hb

theorem scaled_to_compatible (r : L29Rows.IntegerRow) (m : Unified.Theory02.Row) (den : ℕ) (s : ℤ)
    (num : Fin 19 → ℤ) (hd : 0 < den) (hs : 0 < s)
    (eq : ∀ i, m i = (num i : ℝ) / den)
    (bound : ∀ i, r i * (den : ℤ) ≤ s * num i) :
    Compatible (castRow r) m :=
  (halfLines _ _).mp (scaled_to_accepted r m den s num hd hs eq bound)

#print axioms checked_packet
#print axioms controls_scalar
#print axioms scaled_to_accepted
#print axioms scaled_to_compatible
end Old104Semantic