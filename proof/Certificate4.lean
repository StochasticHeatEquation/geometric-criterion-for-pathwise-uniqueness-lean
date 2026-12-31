import Primitive4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree CertDisc CertOrdered CertBatch
noncomputable section
namespace CertPaper
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def TableTest (D : TableArray ℤ) := ∃ a, CertGrid.test a D
theorem table {D : TableArray ℤ} (h : TableTest D)
    (r : Fin 55) (k : Fin 22) (c : Fin 20 → ℝ) {M x β : ℝ}
    (hc : ∀ i, |c i| ≤ M) (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55/10^12*M := by
  obtain ⟨a,ha⟩ := h
  exact CertGrid.tested a r ha k c hc hx hb

variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n))
variable {D : TableArray ℤ} {α : Type}

include hn in
theorem envelope_both (hD : TableTest D) (j : ℕ) (hj : j < 15) {x β : ℝ}
    (h : CertSign.InBox (box n) x β) :
    (∀ r : Fin 55, ∀ v ∈ (positivePanel r).interval,
      |CertStream.row (box n) j v x β - fit2 p.U p.V (fun k l => (positivePanel r).fit
        (samples (box n) D j r p.U p.V k l) v) x β| ≤
        envelope p.U p.V (M (box n)) tableTolerance) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 1/2^30 →
      |CertStream.row (box n) j v x β - fit2 p.U p.V
        (fun k l => CertStream.row (box n) j 0 (p.U.point k) (p.V.point l)) x β| ≤
        allowance (box n) j + envelope p.U p.V (M (box n)) tableTolerance) := by
  obtain ⟨a,ha⟩ := hD
  exact ⟨fun r _ hv => full_positive hn p (CertGrid.pass a ha) j hj r h hv,
    fun _ hv hu => full_zero hn p j hj h hv hu⟩

abbrev Panels := Option (Fin 55)
def rangeV : Panels → Set ℝ
  | none => Set.Icc 0 (1/2^30)
  | some r => (positivePanel r).interval
def unitV : Panels → ℝ → ℝ
  | none => fun v => v*2^30
  | some r => localPt (positivePanel r)

def ControlTest (D : TableArray ℤ) (trees : Panels → Branch α) :=
  ∃ a : Matrices (box n) p.U p.V D,
    check (p.U.n-1) (p.V.n-1) (root0 (fromMatrices a)) (trees none) ∧
    ∀ g r, check (p.U.n-1) (p.V.n-1) (root (fromMatrices a) g r)
      (trees (some (addr5 g r)))

include hn in
theorem controls (hD : TableTest D) (trees : Panels → Branch α) (hc : ControlTest p D trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (q : Panels) {v : ℝ} (hv : v ∈ rangeV q) :
    (∃ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w) ∧
    ∀ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w →
      ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        poly A (unitV q v) u w j / 2^38 := by
  obtain ⟨a,ha⟩ := hD
  obtain ⟨m,e,f⟩ := hc
  refine ⟨CertOrdered.cover p (trees q) h,?_⟩
  intro A u w leaf
  cases q with
  | none => exact zero_pass hn p _ (fromMatrices m) h hv.1 hv.2 leaf e
  | some i =>
    obtain ⟨g,r,rfl⟩ := all55 i
    exact pos_pass hn p _ (fromMatrices m) ha g r h hv leaf (f g r)
#print axioms table
#print axioms envelope_both
#print axioms controls
end CertPaper
