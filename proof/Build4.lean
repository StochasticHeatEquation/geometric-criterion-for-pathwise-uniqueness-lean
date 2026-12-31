import Assembly4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
abbrev Family := ℕ → ℕ → ℕ → ℕ → ℝ
def build (X Y : Panel) (M : ℝ) (extra : ℕ → ℝ) (f : Family)
    (a : ∀ (j : Fin 15) (k : Fin 22) (p : XY X Y), Datum (f j k p.1 p.2)) : Net :=
  fun k j i l =>
    if h : j < 15 ∧ k < 22 ∧ i < X.n ∧ l < Y.n then
      CertDot.top (a ⟨j,h.1⟩ ⟨k,h.2.1⟩ (⟨i,h.2.2.1⟩,⟨l,h.2.2.2⟩)).val +
        adj X Y M + ⌈2^38*extra j⌉ + (if j = 0 then 1024 else 0)
    else 0

theorem build_ok (X Y : Panel) (M : ℝ) (extra : ℕ → ℝ) (f : Family)
    (a : ∀ (j : Fin 15) (k : Fin 22) (p : XY X Y), Datum (f j k p.1 p.2)) :
    ∀ j < 15, Rounded X Y M (extra j) j (build X Y M extra f a) (f j) := by
  intro j hj k hk i hi l hl
  have h : j < 15 ∧ k < 22 ∧ i < X.n ∧ l < Y.n := by
    have hX := X.pos
    have hY := Y.pos
    omega
  refine ⟨_,(a ⟨j,h.1⟩ ⟨k,h.2.1⟩ (⟨i,h.2.2.1⟩,⟨l,h.2.2.2⟩)).ok,?_⟩
  simp only [build,dite_eq_left h,le_refl]
end CertBatch
