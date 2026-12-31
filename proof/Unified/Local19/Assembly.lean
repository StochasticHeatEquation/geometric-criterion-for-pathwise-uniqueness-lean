import Mathlib.Data.Fintype.Sum
import Unified.Local19.Contract
import Unified.Local19.Tensor

/-! From the two bounded products at each global node to one shared
table. Source 25b7dffd, cert-tests, cert-table-proof and cert-instance-proof. -/

noncomputable section
open Finset

namespace Unified.Local19

set_option maxRecDepth 4096

/-- Bounds used by either rectangular matrix product. They may also be
global bounds across multiple rows and columns of the same product. -/
structure Limits where
  e : ℤ
  f : ℤ
  A : ℤ
  B : ℤ

def Limits.cost (c : Limits) (n : ℕ) := charge n c.e c.f c.A c.B

namespace Rule19

/-- Input enclosures for a single entry. The first product only depends
on x and β. The last 475 rows pass through unchanged. -/
structure Inputs (g : Rule19) (x β v : ℝ) (i : Fin 20) where
  W : SmallRow → Grid
  C : Fin shiftedPanel.n → SmallRow → Grid
  U : LastRow → Grid
  F : JointRow → Grid
  pre : Limits
  post : Limits
  hW : ∀ p, (W p).contains (g.smallWeight x β p)
  hC : ∀ j p, (C j p).contains (shiftedPanel.cardinal (g.smallNode p) j)
  hU : ∀ p, (U p).contains (g.lastWeight x β p)
  hF : ∀ p, (F p).contains (shifted v i (g.jointNode p))
  lW : ∀ p, (W p).limits pre.e pre.A
  lC : ∀ j p, (C j p).limits pre.f pre.B
  lU : ∀ p, (U p).limits post.e post.A
  lF : ∀ p, (F p).limits post.f post.B
  lFirst : ∀ j, (outward (center W (C j)) (pre.cost 1710)).limits post.e post.A

namespace Inputs

variable {g : Rule19} {x β v : ℝ} {i : Fin 20} (d : Inputs g x β v i)

def left : JointRow → Grid :=
  Sum.elim (fun j => outward (center d.W (d.C j)) (d.pre.cost 1710)) d.U

theorem left_contains (p : JointRow) : (d.left p).contains (g.jointWeight x β p) := by
  cases p with
  | inl j =>
    have h := dot_enclosure d.hW (d.hC j) d.lW (d.lC j)
    rw [show Fintype.card SmallRow = 1710 by simp [SmallRow]] at h
    change (outward (center d.W (d.C j)) (d.pre.cost 1710)).contains (g.first x β j)
    apply round_outward
    exact h
  | inr p => exact d.hU p

theorem left_limits (p : JointRow) : (d.left p).limits d.post.e d.post.A := by
  cases p with
  | inl j => exact d.lFirst j
  | inr p => exact d.lU p

theorem encloses :
    encloses448 (center d.left d.F) (d.post.cost 507) (g.discrete x β v i) := by
  have h := dot_enclosure d.left_contains d.hF d.left_limits d.lF
  have hn : Fintype.card (Fin shiftedPanel.n) = 32 := Fintype.card_fin shiftedPanel.n
  have hl : Fintype.card LastRow = 475 := by simp [LastRow]
  have hc : Fintype.card JointRow = 507 :=
    (Fintype.card_sum (α := Fin shiftedPanel.n) (β := LastRow)).trans
      (congrArg₂ Nat.add hn hl)
  rw [hc] at h
  exact h

end Inputs

variable (g : Rule19) (v : Fin 55 → Fin 22 → ℝ)

/-- The same amplitude nodes are reused at all 247 parameter nodes. -/
def values : TableArray ℝ :=
  fun r k j l i => g.discrete (globalX.point j) (globalBeta.point l) (v r k) i

structure Assembly (T : TestedTable) where
  data : ∀ r k j l i, Inputs g (globalX.point j) (globalBeta.point l) (v r k) i
  matchZ : ∀ r k j l i, T.z r k i j l =
    center (data r k j l i).left (data r k j l i).F
  matchErr : ∀ r k j l i, T.err r k i j l = (data r k j l i).post.cost 507

variable {g v} {T : TestedTable}

theorem Assembly.tested (a : g.Assembly v T) (r k i j l) :
    encloses448 (T.z r k i j l) (T.err r k i j l) (g.values v r k j l i) := by
  rw [a.matchZ, a.matchErr]
  exact (a.data r k j l i).encloses

def Assembly.shared (a : g.Assembly v T) (y : TableArray ℝ)
    (hy : ∀ r k j l i, |y r k j l i - g.values v r k j l i| ≤ 1 / 10 ^ 15) :
    SharedTable := T.shared (g.values v) y a.tested hy

end Rule19
end Unified.Local19
