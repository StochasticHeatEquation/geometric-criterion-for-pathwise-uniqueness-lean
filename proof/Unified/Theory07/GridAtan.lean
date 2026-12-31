import Unified.Theory07.AtanSeries

namespace Unified.Theory07.Grid
open Real Fixed
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def root (a : Interval) : Interval :=
  ⟨Nat.sqrt (a.lo*S).toNat, Nat.sqrt (a.hi*S).toNat + 1⟩

theorem root_mem {a : Interval} {x : ℝ} (h : inside a x) (hl : 0 ≤ a.lo) :
    inside (root a) (√x) := by
  have hp := scale_pos
  have hs : 0 < S := by decide
  have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast hl) hp.le).trans (ends h).1
  have h₁ : (root a).lo ^ 2 ≤ a.lo*S := by
    have he := Nat.sqrt_le' (a.lo*S).toNat
    have hf := (Int.ofNat_le.mpr he)
    rw [Int.toNat_of_nonneg (mul_nonneg hl hs.le)] at hf
    simpa [root] using hf
  have h₂ : a.hi*S < (root a).hi^2 := by
    have h' := hl.trans (ordered h)
    have hf := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt' (a.hi*S).toNat)
    rw [Int.toNat_of_nonneg (mul_nonneg h' hs.le)] at hf
    simpa [root] using hf
  have hv : (√x*S)^2 = x*S*S := by rw [mul_pow,sq_sqrt hx]; ring
  rw [scaled] at h ⊢
  constructor
  · have he : ((root a).lo:ℝ)^2 ≤ (a.lo:ℝ)*S := by exact_mod_cast h₁
    exact le_of_sq_le_sq (by rw [hv];exact he.trans (mul_le_mul_of_nonneg_right h.1 hp.le))
      (by positivity)
  · have he : (a.hi:ℝ)*S < ((root a).hi:ℝ)^2 := by exact_mod_cast h₂
    exact le_of_sq_le_sq (by rw [hv];exact (mul_le_mul_of_nonneg_right h.2 hp.le).trans he.le)
      (by unfold root; simp; positivity)

def baseRoot (a : Interval) := add one (mul a a)
def halfStep (a : Interval) := divide a (add one (root (baseRoot a)))
def reduceAtan (a : Interval) := halfStep (halfStep (halfStep (halfStep a)))
def atanGrid (a : Interval) := mul (point 16) (minorAtan (reduceAtan a))
def okAtan (a : Interval) : Bool := decide (0 ≤ a.lo ∧ 8*(reduceAtan a).hi ≤ S)
def piGrid := mul (point 4) (atanGrid one)

theorem halfStep_mem {a : Interval} {x : ℝ} (h : inside a x) (hl : 0 ≤ a.lo) :
    inside (halfStep a) (x/(1+√(1+x*x))) ∧ 0 ≤ (halfStep a).lo := by
  have hp : 0 ≤ (baseRoot a).lo := by
    have hr := hl.trans (ordered h)
    simp only [baseRoot,add,one,point,mul]
    refine add_nonneg (by decide) (Int.ediv_nonneg ?_ (by decide))
    simp only [le_min_iff]
    exact ⟨⟨mul_nonneg hl hl,mul_nonneg hl hr⟩,mul_nonneg hr hl,mul_nonneg hr hr⟩
  have hb := root_mem (add_mem one_mem (mul_mem h h)) hp
  have hc := add_mem one_mem hb
  have hd : 0 < (add one (root (baseRoot a))).lo :=
    add_pos_of_pos_of_nonneg (by decide : 0 < one.lo) (by unfold root; simp)
  refine ⟨divide_mem h hc hd,?_⟩
  have hk := hd.trans_le (ordered hc)
  have h0 : 0 ≤ (inv (add one (root (baseRoot a)))).lo :=
    Int.ediv_nonneg (by decide : 0 ≤ S*S) hk.le
  have h1 := h0.trans (ordered (inv_mem hc hd))
  have hr := hl.trans (ordered h)
  apply Int.ediv_nonneg _ (by decide : 0 ≤ S)
  simp only [le_min_iff]
  exact ⟨⟨mul_nonneg hl h0,mul_nonneg hl h1⟩,mul_nonneg hr h0,mul_nonneg hr h1⟩

theorem atanGrid_mem {a : Interval} {x : ℝ} (h : inside a x) (ok : okAtan a = true) :
    inside (atanGrid a) (arctan x) := by
  simp only [okAtan,decide_eq_true_eq] at ok
  obtain ⟨ha,h₁⟩ := halfStep_mem h ok.1
  obtain ⟨hb,h₂⟩ := halfStep_mem ha h₁
  obtain ⟨hc,h₃⟩ := halfStep_mem hb h₂
  obtain ⟨hd,h₄⟩ := halfStep_mem hc h₃
  have hh := mul_mem (point_mem 16) (minorAtan_mem hd h₄ ok.2)
  have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast ok.1) scale_pos.le).trans (ends h).1
  refine Eq.mp (congrArg (inside (atanGrid a)) ?_) hh
  conv_rhs =>
    rw [half_angle hx, half_angle (by positivity), half_angle (by positivity),
      half_angle (by positivity)]
  push_cast
  ring

theorem piGrid_mem : inside piGrid π := by
  have hh := mul_mem (point_mem 4) (atanGrid_mem one_mem (by decide +kernel))
  rw [arctan_one,Int.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
  exact hh

#print axioms root_mem
#print axioms halfStep_mem
#print axioms atanGrid_mem
#print axioms piGrid_mem
end Unified.Theory07.Grid
