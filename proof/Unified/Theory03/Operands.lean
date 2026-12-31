import Unified.Theory03.HeatData
import Unified.Theory03.Exponential

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem arg_holds (i : ℕ) (hi : i < 26) : Holds (arg i) (gridX i) := by
  have h := List.all_eq_true.mp gridChecked i (List.mem_range.mpr hi)
  unfold gridTest at h
  unfold gridX Holds
  generalize rationalArg i = v at h ⊢
  obtain ⟨p,q⟩ := v
  simp only [decide_eq_true_eq] at h
  obtain ⟨hp,hpq,hl,hu⟩ := h
  have hq : (0:ℝ) < q := by exact_mod_cast hp.trans hpq
  dsimp only
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, div_le_iff₀ hq]
  exact_mod_cast And.intro hl hu

theorem of_sub {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (add a (neg b)) (x-y) := by
  rw [sub_eq_add_neg]
  exact of_add ha (of_neg hb)

theorem of_divide {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    (hp : 0 < b.lo) : Holds (divide a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact of_mul ha (of_inv hb (by exact_mod_cast hp))

theorem holds_two : Holds two 2 := by simpa [two] using of_point 2

theorem half {a : I} {x : ℝ} (ha : Holds a x) :
    Holds (divInt a 2) (x/2) := by
  simpa only [Int.cast_ofNat] using of_divInt ha (k := 2) (by norm_num)

theorem argGuards (i : ℕ) (hi : i < 26) :
    0 < (arg i).lo ∧ 0 < (add one (neg (arg i))).lo ∧
    0 < (mul (arg i) (square (add one (neg (arg i))))).lo := by
  have h := List.all_eq_true.mp allGuards i (List.mem_range.mpr hi)
  simp only [heatGuards,decide_eq_true_eq] at h
  refine ⟨h.1,?_,h.2.2⟩
  have he := h.2.1
  simp only [add,one,point,one_mul,neg]
  omega

def geomPair (i : ℕ) := (auxiliary[2]?.getD [])[i]?.getD (0,1)
def geomX (i : ℕ) := ((geomPair i).1 : ℝ) / (geomPair i).2

theorem geomChecks : (List.range 16).all (fun i =>
    decide (0 < (geomPair i).1 ∧ 0 < (geomPair i).2 ∧
      (auxiliary[2]?.getD [])[i]? = some (geomPair i))) = true := by decide +kernel

theorem geom_holds (i : ℕ) (hi : i < 16) : Holds (geom i) (geomX i) := by
  have h := List.all_eq_true.mp geomChecks i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at h
  have hp : (0:ℝ) < (((geomPair i).2:ℤ):ℝ) := by exact_mod_cast h.2.1
  have hh := of_divInt (of_point ((geomPair i).1:ℤ)) hp
  rw [Int.cast_natCast, Int.cast_natCast] at hh
  exact hh

theorem geomRead (i : ℕ) (hi : i < 16) :
    cacheExps[i]? = some (expGrid (geom i)) ∧
    cacheNegExps[i]? = some (expGrid (neg (geom i))) ∧
    Holds (cacheExps[i]?.getD one) (Real.exp (geomX i)) ∧
    Holds (cacheNegExps[i]?.getD one) (Real.exp (-geomX i)) := by
  have h := geom_holds i hi
  rw [exactExps,exactNegExps,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa)]
  simp only [List.getElem_range, Option.map_some, Function.comp_apply,
    Option.getD_some, true_and]
  exact ⟨expGrid_correct h,expGrid_correct (of_neg h)⟩

theorem moment_pos (i : ℕ) (hi : i < 16) :
    0 < (add (add (cacheExps[i]?.getD one) (neg one)) (neg (geom i))).lo :=
  moment_guard i (List.mem_range.mpr hi)

theorem real_moment_pos (i : ℕ) (hi : i < 16) :
    0 < Real.exp (geomX i) - 1 - geomX i := by
  have hb := of_sub (of_sub (geomRead i hi).2.2.1 holds_one) (geom_holds i hi)
  apply pos_of_mul_pos_left _ scale_pos.le
  exact lt_of_lt_of_le (by exact_mod_cast moment_pos i hi) hb.1

#print axioms arg_holds
#print axioms of_sub
#print axioms of_divide
#print axioms holds_two
#print axioms half
#print axioms argGuards
#print axioms geomChecks
#print axioms geom_holds
#print axioms geomRead
#print axioms moment_pos
#print axioms real_moment_pos
end
end Unified.Theory03.Fixed
