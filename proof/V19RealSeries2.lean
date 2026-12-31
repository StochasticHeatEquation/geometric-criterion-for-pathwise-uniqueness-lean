import V19OpsFast
import WeightExp
noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 2600
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI


theorem old_exp_terms {y : I} {x : ℝ} (h : Holds y x)
    (n j : ℕ) (hn : j+n=42) :
    Holds (Trans.expTerms y n) (Unified.Theory07.Grid.Series.series x j n) := by
  induction n generalizing j with
  | zero =>
    rw [show Unified.Theory07.Grid.Series.series x j 0 = 1 by simp [Unified.Theory07.Grid.Series.series,Nat.factorial_ne_zero]]
    exact Holds.one
  | succ n ih =>
    have g := Holds.add Holds.one (Holds.div (Holds.mul h (ih (j+1) (by omega)))
      (by omega : 0 < 42-(n:ℤ)))
    have e : ((42-(n:ℤ):ℤ):ℝ) = (j:ℝ)+1 := by exact_mod_cast (show (42-(n:ℤ)) = j+1 by omega)
    rw [e] at g
    rw [Unified.Theory07.Grid.Series.series_succ,Trans.expTerms]
    exact g

theorem old_log_terms {y : I} {x : ℝ} (h : Holds y x)
    (n j : ℕ) (hn : j+n=75) :
    Holds (Trans.oddTerms y n) (Unified.Theory07.Grid.Series.horner id x n j) := by
  induction n generalizing j with
  | zero => exact Holds.zero
  | succ n ih =>
    have g := Holds.add (Holds.mul (ih (j+1) (by omega)) h)
      (Holds.div Holds.one (by omega : 0 < 2*(74-(n:ℤ))+1))
    have e : ((2*(74-(n:ℤ))+1:ℤ):ℝ) = 2*(j:ℝ)+1 := by
      exact_mod_cast (show (2*(74-(n:ℤ))+1) = 2*j+1 by omega)
    rw [e,mul_comm _ x] at g
    rw [Unified.Theory07.Grid.Series.horner,Trans.oddTerms]
    exact g


theorem old_log_two : Holds Trans.lnTwo (Real.log 2) := by
  let z := Fixed.divide (Width.delta (Fixed.point 2) Fixed.one) (Fixed.add (Fixed.point 2) Fixed.one)
  have hz : Holds z (Unified.Theory07.Grid.Series.ratio 2) :=
    (Holds.two.sub Holds.one).quo (Holds.two.add Holds.one) (by decide)
  have a : Holds (Fixed.mul z z) ((Unified.Theory07.Grid.Series.ratio 2)^2) := by
    rw [sq]
    exact hz.mul hz
  have g := (Holds.two.mul hz).mul (old_log_terms a 75 0 rfl)
  exact g.eps (Unified.Theory07.Grid.Series.tail (by norm_num : (1:ℝ)≤2) le_rfl)

#print axioms old_log_two
#print axioms old_exp_terms
end V19Receipt
