import OldAngleLogExp
import OldAngleExtent

noncomputable section
namespace L29Grid.OldAngleSemantic
open Real MeasureTheory Theory05.Universal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Historical Gaussian and field use exact old log/exp wrappers and the
literal common-denominator W interval, not a recomputed reduced key. -/
def rawGi (t : Interval) := LegacyLogExp.expI (divInt (neg (mul t t)) 2)
def rawWG (w t : Interval) := mul w (rawGi t)
def rawDen (w t : Interval) := add one (rawWG w t)
def rawU (w t : Interval) := divide (rawWG w t) (rawDen w t)
def rawField (j : ℕ) (w t : Interval) : Theory05.Fixed.Fields :=
  let U := rawU w t
  let W := LegacyLogExp.expI (sub (divInt (mul (oldA j) (mul t t)) 2)
    (mul (oldH j) (LegacyLogExp.logI (rawDen w t))))
  ⟨L29Grid.castI t,L29Grid.castI (rawGi t),L29Grid.castI W,
    L29Grid.castI (add (oldA j) (mul (oldH j) U)),
    L29Grid.castI (mul (mul (oldH j) U) (sub one U))⟩

theorem raw_field_mem (j : ℕ) {wI t : Interval} {w v : ℝ}
    (hwI : inside wI w) (ht : inside t v) (hb : 0 < (add one (betaI j)).lo)
    (hd : 0 < (rawDen wI t).lo) :
    Theory05.Fixed.full (rawField j wI t) (general_hAt j) w v := by
  obtain ⟨hh,ha⟩ := old_h_a_mem j hb
  have hy : inside (mul t t) (v^2) := by rw [pow_two]; exact mul_mem ht ht
  have hg : inside (rawGi t) (Theory05.gauss v) := by
    unfold rawGi Theory05.gauss
    apply LegacyLogExp.old_exp_sound
    simpa only [neg_div,Int.cast_ofNat] using
      (divInt_mem (neg_mem hy) (by decide : (0:ℤ)<2))
  have hw := mul_mem hwI hg
  have he := add_mem one_mem hw
  have hu := divide_mem hw he hd
  have hf := LegacyLogExp.old_exp_sound
    (sub_mem (divInt_mem (mul_mem ha hy) (by decide : (0:ℤ)<2))
      (mul_mem hh (LegacyLogExp.old_log_sound he hd)))
  exact ⟨⟨L29Grid.cast_mem ht,L29Grid.cast_mem hf,L29Grid.cast_mem hg⟩,
    L29Grid.cast_mem (add_mem ha (mul_mem hh hu)),
    L29Grid.cast_mem (mul_mem (mul_mem hh hu) (sub_mem one_mem hu))⟩

/-- Old ScanGrid.node's literal integer point/cell endpoints. -/
def rawPoint (i : ℕ) : Interval :=
  let t := (i:ℤ)*(S/128)
  ⟨t,t⟩
def rawCell (i : ℕ) : Interval :=
  let t := (i:ℤ)*(S/128)
  ⟨t-S/128,t+S/128⟩

theorem raw_point_sound (i : ℕ) :
    inside (rawPoint i) ((i:ℝ)/128) := by
  rw [scaled]
  unfold rawPoint
  have he : ((S/128:ℤ):ℝ) = (S:ℝ)/128 := by norm_num [S]
  push_cast
  rw [he]
  constructor <;> ring_nf <;> exact le_rfl

theorem raw_cell_sound (i : ℕ) {u : ℝ} (hu : |u-(i:ℝ)/128| ≤ 1/128) :
    inside (rawCell i) u := by
  rw [scaled]
  unfold rawCell
  have he : ((S/128:ℤ):ℝ) = (S:ℝ)/128 := by norm_num [S]
  push_cast
  rw [he]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  constructor
  · have h := mul_le_mul_of_nonneg_right h₁ scale_pos.le
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_right h₂ scale_pos.le
    nlinarith only [h]

/- Source level legacy applyL exactly as in ScanGrid.evaluate, but in the
ordinary interval type. It is the same grouping as Fixed.linear. -/
namespace LegacyLinear
open Theory05
open Theory05.Fixed

def eval (q : Coeff) (r : Fields) (second : Bool) : Triple Theory05.Interval :=
  let y := mul r.t r.t
  let z := r.g
  let f := r.W
  let l := q.lam
  let b := q.b
  let step := q.rho
  let c := mul (mul (mul (point 2) l) b) step
  let qd := mul (mul (neg l) b) (mul step step)
  let applyL := fun x₀ x₁ x₂ x₃ x₄ =>
    (⟨add (add (sub x₀ (mul l x₂)) (mul q.A x₃)) (mul q.B x₄),
      mul c x₁,mul qd x₀⟩ : Triple Theory05.Interval)
  if second then
    let a := r.a
    let j := sub a (point 1)
    let v := r.v
    let p := add a (mul y (sub (mul a a) v))
    let t := add j (mul y (sub (mul j j) v))
    applyL (mul f p) (mul (mul r.t f) (add (mul (point 2) a) p))
      (mul f (add (point 2) (mul y (add (mul (point 4) a) p))))
      (mul (mul f z) t)
      (mul (mul f z) (add (point 2) (mul y (add (mul (point 4) j) t))))
  else applyL f (mul r.t f) (mul y f) (mul f z) (mul (mul y f) z)

theorem eval_first (q : Coeff) (r : Fields) :
    eval q r false = firstI q r := rfl
theorem eval_second (q : Coeff) (r : Fields) :
    eval q r true = secondI q r := rfl
end LegacyLinear

def legacyNode {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (i : ℕ) :
    Theory05.Node :=
  let p := LegacyLinear.eval (oldCoeff e) (rawField j g.w (rawPoint i)) false
  let q := LegacyLinear.eval (oldCoeff e) (rawField j g.w (rawCell i)) true
  Theory05.Fixed.pair p q

def sampleAt {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (i : ℕ) :
    Theory05.Sample :=
  Theory05.Fixed.sample (oldCoeff e) (rawField j g.w (rawPoint i))
    (rawField j g.w (rawCell i)) (general_hAt j) (k.w:ℝ) ((i:ℝ)/128)

theorem sampleAt_t {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (i : ℕ) :
    (sampleAt e i).t = (i:ℝ)/128 := rfl

theorem sampleAt_exact {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (i : ℕ) :
    (sampleAt e i).q = legacyNode e i := rfl

theorem sampleAt_sound {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (i : ℕ)
    (hb : 0 < (add one (betaI j)).lo)
    (hdp : 0 < (rawDen g.w (rawPoint i)).lo)
    (hdc : 0 < (rawDen g.w (rawCell i)).lo) :
    Theory05.Inputs (general_used j (L29Grid.param k j)) (general_hAt j) (k.w:ℝ) (sampleAt e i) :=
  Theory05.Fixed.sample_inputs (old_coeff_sound e)
    (raw_field_mem j g.hw (raw_point_sound i) hb hdp).1
    (fun u hu => raw_field_mem j g.hw (raw_cell_sound i hu) hb hdc)

#print axioms raw_field_mem
#print axioms raw_point_sound
#print axioms raw_cell_sound
#print axioms LegacyLinear.eval_first
#print axioms LegacyLinear.eval_second
#print axioms sampleAt_exact
#print axioms sampleAt_sound
end L29Grid.OldAngleSemantic
