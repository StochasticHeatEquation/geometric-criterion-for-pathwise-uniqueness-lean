import G04CatalogSuppTail
import Unified.Joint104.CalcArcData
import OldAngleExtent

noncomputable section
namespace L18Link19.Direct.CatalogArc
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open L29Grid.OldAngleSemantic (old_root_mem)
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxRecDepth 12000
set_option maxHeartbeats 380000
set_option exponentiation.threshold 1024

def half (x : ℝ) := x/(1+√(1+x*x))

theorem step_mem {a b : I} {x : ℝ} (ha : Mem a x) (hb : Legal a b) :
    Mem (step a b) (half x) := by
  have hroot : L29Grid.OldAngleSemantic.OldRoot (lift (add one (mul a a))) (lift b) := hb.1
  have hr : Mem b (√(1+x*x)) := old_root_mem (one_ok.add (ha.mul ha)) hroot
  exact ha.quot (one_ok.add hr) hb.2

theorem lift_horner (u : I) (n : ℕ) : lift (horner u n) =
    Grid.oddAtan (lift u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [horner,Grid.oddAtan,lift_add,lift_mul,lift_divInt,show lift one = Grid.Fixed.one from rfl,ih]

theorem minor_mem {a : I} {x : ℝ} (ha : Mem a x) (hl : 0 ≤ a.lo) (hu : a.hi ≤ S/8) :
    Mem (add (mul a (horner (neg (mul a a)) 40)) ⟨-1,1⟩) (arctan x) := by
  unfold Mem
  rw [lift_add,lift_mul,lift_horner,lift_neg,lift_mul]
  have h : 8*(lift a).hi ≤ Grid.Fixed.S := by
    change 8*a.hi ≤ S
    have e : 8*(S/8) = S := by decide +kernel
    omega
  exact Grid.minorAtan_mem ha hl h

theorem point_scaled_mem (n : ℤ) : Mem ⟨n,n⟩ ((n:ℝ)/2^224) := by
  constructor <;> rfl

theorem result_mem {n : ℤ} {w : Arc.Roots} (h : Arc.LegalSteps n w) :
    Mem (Arc.result n w) (arctan ((n:ℝ)/2^224)) := by
  obtain ⟨hn,hp,hq,hr,hs,hl,hu⟩ := h
  let x := (n:ℝ)/2^224
  have hx : 0 ≤ x := by unfold x; positivity
  have s1 := step_mem (point_scaled_mem n) hp
  have s2 := step_mem s1 hq
  have s3 := step_mem s2 hr
  have s4 := step_mem s3 hs
  have z := (point_ok 16).mul (minor_mem s4 hl hu)
  have e : arctan x = 16 * arctan (half (half (half (half x)))) := by
    unfold half
    conv_lhs => rw [Grid.half_angle hx,Grid.half_angle (by positivity),Grid.half_angle (by positivity),Grid.half_angle (by positivity)]
    ring
  change Mem (Arc.result n w) (arctan x)
  rw [e]
  exact z

theorem angleAt_mem {i : ℕ} {x : ℝ} (hi : i < 27) (hx : Mem (Arc.input i) x) :
    Mem (Arc.angleAt i) (arctan x) := by
  have hi' : i < Arc.data.length := by rw [Arc.verified.1]; exact hi
  let w := Arc.data[i]'hi'
  have hw : Arc.data[i]? = some w := List.getElem?_eq_getElem hi'
  have hm : (i,w) ∈ (List.range 27).zip Arc.data := by
    apply List.mem_of_getElem?
    exact List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range hi,hw⟩
  obtain ⟨hL,hH,hEq⟩ := Arc.verified.2 (i,w) hm
  have l := result_mem hL
  have u := result_mem hH
  unfold Arc.angleAt
  rw [hw]
  simp only [Option.map_some,Option.getD_some]
  rw [hEq]
  change ((Arc.result (Arc.input i).lo w.1).lo:ℝ)/2^224 ≤ arctan x ∧
    arctan x ≤ ((Arc.result (Arc.input i).hi w.2.1).hi:ℝ)/2^224
  exact ⟨l.1.trans (Real.arctan_mono hx.1), (Real.arctan_mono hx.2).trans u.2⟩

#print axioms step_mem
#print axioms lift_horner
#print axioms result_mem
#print axioms angleAt_mem
end L18Link19.Direct.CatalogArc
end
