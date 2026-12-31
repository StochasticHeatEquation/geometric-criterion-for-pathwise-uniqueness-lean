import OldAngleOddsDown
import OldAngleOddsUp
import OldAngleSeriesDown
import OldAngleSeriesUpCompressed

noncomputable section
namespace L29Grid.OldAngleSemantic.LegacyLogExp
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 12500

/-- Historical ScanGrid log/exp wrappers at the identical integer interval
arithmetic; the four unrolled stages were proved symbolically in separate
ordinary modules (no certificate values evaluated). -/
def unit : Nat := 2^224
def rnd (bias a : Nat) := (a+bias) >>> 224
def logUnit (x : Interval) :=
  let z := mul (add x (neg one)) (inv (add x one))
  let l := z.lo.toNat
  let u := z.hi.toNat
  let b := unit-1
  let a := rnd 0 (2*l*LegacyOddsDown.oddsDown (rnd 0 (l*l)))
  let c := rnd b (2*u*LegacyOddsUp.oddsUp (rnd b (u*u)))
  (⟨a,c+1⟩ : Interval)
def logAt (n : Int) :=
  let k := (n.toNat.log2 : Int)-224
  let x := if k < 0 then
      let v := n*2^(-k).toNat
      (⟨v,v⟩ : Interval)
    else divInt ⟨n,n⟩ (2^k.toNat)
  add (logUnit x) (mul (point k) (logUnit (point 2)))
def logI (x : Interval) : Interval := ⟨(logAt x.lo).lo,(logAt x.hi).hi⟩
def sq (bias : Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => let t := sq bias a n; rnd bias (t*t)
def expAt (x : Int) :=
  let n := x.natAbs
  let k := n.log2-221
  let b := unit-1
  let l := sq 0 (LegacySeriesDown.seriesDown (n >>> k)) k
  let u := sq b (LegacySeriesUpCompressed.seriesUp ((n + 2^k - 1) >>> k) + 1) k
  if x < 0 then inv ⟨l,u⟩ else (⟨l,u⟩ : Interval)
def expI (x : Interval) : Interval := ⟨(expAt x.lo).lo,(expAt x.hi).hi⟩

theorem logUnit_exact (x : Interval) : logUnit x = Lanes.logUnit x := by
  unfold logUnit Lanes.logUnit Lanes.finishLog
  dsimp only
  rw [LegacyOddsDown.oddsDown_exact,LegacyOddsUp.oddsUp_exact]
  rfl
theorem logAt_exact (x : Int) : logAt x = Lanes.logAt x := by
  unfold logAt Lanes.logAt
  dsimp only
  rw [logUnit_exact,logUnit_exact]
  rfl
theorem logI_exact (x : Interval) : logI x = Lanes.logI x := by
  unfold logI Lanes.logI
  rw [logAt_exact,logAt_exact]
theorem sq_exact (b a n : Nat) : sq b a n = Lanes.squares b a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sq,Lanes.squares,ih]
    rfl
theorem expAt_exact (x : Int) : expAt x = Lanes.expAt x := by
  unfold expAt
  dsimp only
  rw [LegacySeriesDown.seriesDown_exact,LegacySeriesUpCompressed.seriesUp_exact,sq_exact,sq_exact]
  rfl
theorem expI_exact (x : Interval) : expI x = Lanes.expI x := by
  unfold expI Lanes.expI
  rw [expAt_exact,expAt_exact]

theorem old_log_sound {a : Interval} {x : ℝ} (ha : inside a x) (hp : 0 < a.lo) :
    inside (logI a) (Real.log x) := by
  rw [logI_exact]; exact Lanes.logI_mem ha hp
theorem old_exp_sound {a : Interval} {x : ℝ} (ha : inside a x) :
    inside (expI a) (Real.exp x) := by
  rw [expI_exact]; exact Lanes.expI_mem ha

#print axioms logI_exact
#print axioms expI_exact
#print axioms old_log_sound
#print axioms old_exp_sound
end L29Grid.OldAngleSemantic.LegacyLogExp
