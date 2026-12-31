import Old104ConcreteInterpolation
import Assembly4

noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Joint104.Literal.Width
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

private theorem op : inside (toI Joint104.Literal.Fixed.one) 1 := by rw [one_eq]; exact one_mem
private theorem pt (n : ℤ) : inside (toI (Joint104.Literal.Fixed.point n)) (n:ℝ) := by rw [point_eq]; exact point_mem n
private theorem negS {a : OldI} {x : ℝ} (h : inside (toI a) x) : inside (toI (Joint104.Literal.Fixed.neg a)) (-x) := by rw [neg_eq]; exact neg_mem h
private theorem addS {a b : OldI} {x y : ℝ} (h : inside (toI a) x) (g : inside (toI b) y) : inside (toI (Joint104.Literal.Fixed.add a b)) (x+y) := by rw [add_eq]; exact add_mem h g
private theorem mulS {a b : OldI} {x y : ℝ} (h : inside (toI a) x) (g : inside (toI b) y) : inside (toI (Joint104.Literal.Fixed.mul a b)) (x*y) := by rw [mul_eq]; exact mul_mem h g
private theorem deltaS {a b : OldI} {x y : ℝ} (h : inside (toI a) x) (g : inside (toI b) y) : inside (toI (delta a b)) (x-y) := by unfold delta; rw [add_eq,neg_eq]; exact sub_mem h g
private theorem dintS {a : OldI} {x : ℝ} {k : ℤ} (h : inside (toI a) x) (hk : 0 < k) : inside (toI (Joint104.Literal.Fixed.divInt a k)) (x/(k:ℝ)) := by rw [divInt_eq]; exact divInt_mem h hk
private theorem ddivS {a b : OldI} {x y : ℝ} (h : inside (toI a) x) (g : inside (toI b) y) (hp : 0 < b.lo) : inside (toI (Joint104.Literal.Fixed.divide a b)) (x/y) := by rw [divide_eq]; exact divide_mem h g hp

theorem old_mul2_lo (a : OldI) (ho : a.lo ≤ a.hi) :
    (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.point 2) a).lo = 2*a.lo := by
  have hs : 0 < Joint104.Literal.Fixed.S := by decide
  have hm : 2*Joint104.Literal.Fixed.S*a.lo ≤ 2*Joint104.Literal.Fixed.S*a.hi :=
    Int.mul_le_mul_of_nonneg_left ho (by positivity)
  unfold Joint104.Literal.Fixed.mul Joint104.Literal.Fixed.point
  dsimp only
  rw [min_eq_left hm,min_self]
  rw [show 2*Joint104.Literal.Fixed.S*a.lo = (2*a.lo)*Joint104.Literal.Fixed.S by ring,
    Int.mul_ediv_cancel _ hs.ne']

/-- Exact real evaluation of the actual historic 31 entries, retaining their
original operations and arrangement. -/
def oldRealWeights (x β a : ℝ) : List ℝ :=
  let d := (2-β)*x
  let k := (1/x-1)/2
  let p := β+d
  let α := 1+p
  let t := 1-β
  let l := (119:ℝ)/100
  let L := (17:ℝ)/25
  let half := (1:ℝ)/2
  let inv2d := (-t)/(2*d)
  let v := L*α*p
  let dd := L*d*d
  let row := [
    a,k*d,half,half,
    L*d,dd,(-L)*d,v,
    inv2d,inv2d,
    inv2d,inv2d,(-t)/2,
    (-2)*l*d/t,
    a+d*l*l/t,k*d,
    v,(-L)*(α+p)*d,dd,
    (-2)*L*α*p,2*L*α*d,
    a-d/(2*t),k*d,
    (-L)*p*d,dd,
    (1+d/t)/2,
    L*α*d,
    half]
  (row.map (t * ·)) ++ [-1,-1,-1]

theorem old_weighted_sound (z b : OldI) (second : Bool) {x β : ℝ}
    (hz : inside (toI z) x) (hb : inside (toI b) β)
    (hzp : 0 < z.lo)
    (htp : 0 < (delta Joint104.Literal.Fixed.one b).lo)
    (hdp : 0 < (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).lo)
    (htord : (delta Joint104.Literal.Fixed.one b).lo ≤ (delta Joint104.Literal.Fixed.one b).hi)
    (hdord : (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).lo ≤
      (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).hi)
    (ha : (if second then 10*((1/x-1)/2)-13/2 else 1) = CertRows.shape x) :
    List.Forall₂ (fun i q => inside (toI i) q) (weighted z b second) (oldRealWeights x β (CertRows.shape x)) := by
  have hd := mulS (deltaS (pt 2) hb) hz
  have hk := dintS (deltaS (ddivS op hz hzp) op) (by decide : (0:ℤ)<2)
  have hp := addS hb hd
  have hα := addS op hp
  have ht := deltaS op hb
  have hA : inside (toI (if second then delta (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.point 10)
      (Joint104.Literal.Fixed.divInt (delta (Joint104.Literal.Fixed.divide Joint104.Literal.Fixed.one z)
        Joint104.Literal.Fixed.one) 2)) (ratio 13 2) else Joint104.Literal.Fixed.one)) (CertRows.shape x) := by
    rw [← ha]
    cases second
    · exact op
    · exact deltaS (mulS (pt 10) hk) (old_ratio_mem 13 2 (by decide))
  have hl := old_ratio_mem 119 100 (by decide)
  have hL := old_ratio_mem 17 25 (by decide)
  have hh := dintS op (by decide : (0:ℤ)<2)
  have h2d : 0 < (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.point 2)
    (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z)).lo := by rw [old_mul2_lo _ hdord]; omega
  have h2t : 0 < (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.point 2)
    (delta Joint104.Literal.Fixed.one b)).lo := by rw [old_mul2_lo _ htord]; omega
  have hi2d := ddivS (negS ht) (mulS (pt 2) hd) h2d
  have hv := mulS (mulS hL hα) hp
  have hdd := mulS (mulS hL hd) hd
  unfold weighted oldRealWeights
  dsimp only
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  exact List.Forall₂.cons (mulS ht hA) (List.Forall₂.cons (mulS ht (mulS hk hd)) (List.Forall₂.cons (mulS ht hh)
    (List.Forall₂.cons (mulS ht hh) (List.Forall₂.cons (mulS ht (mulS hL hd)) (List.Forall₂.cons (mulS ht hdd)
    (List.Forall₂.cons (mulS ht (mulS (negS hL) hd)) (List.Forall₂.cons (mulS ht hv)
    (List.Forall₂.cons (mulS ht hi2d) (List.Forall₂.cons (mulS ht hi2d)
    (List.Forall₂.cons (mulS ht hi2d) (List.Forall₂.cons (mulS ht hi2d)
    (List.Forall₂.cons (mulS ht (dintS (negS ht) (by decide : (0:ℤ)<2)))
    (List.Forall₂.cons (mulS ht (ddivS (mulS (mulS (pt (-2)) hl) hd) ht htp))
    (List.Forall₂.cons (mulS ht (addS hA (ddivS (mulS (mulS hd hl) hl) ht htp)))
    (List.Forall₂.cons (mulS ht (mulS hk hd)) (List.Forall₂.cons (mulS ht hv)
    (List.Forall₂.cons (mulS ht (mulS (mulS (negS hL) (addS hα hp)) hd))
    (List.Forall₂.cons (mulS ht hdd)
    (List.Forall₂.cons (mulS ht (mulS (mulS (mulS (pt (-2)) hL) hα) hp))
    (List.Forall₂.cons (mulS ht (mulS (mulS (mulS (pt 2) hL) hα) hd))
    (List.Forall₂.cons (mulS ht (deltaS hA (ddivS hd (mulS (pt 2) ht) h2t)))
    (List.Forall₂.cons (mulS ht (mulS hk hd))
    (List.Forall₂.cons (mulS ht (mulS (mulS (negS hL) hp) hd))
    (List.Forall₂.cons (mulS ht hdd)
    (List.Forall₂.cons (mulS ht (dintS (addS op (ddivS hd ht htp)) (by decide : (0:ℤ)<2)))
    (List.Forall₂.cons (mulS ht (mulS (mulS hL hα) hd))
    (List.Forall₂.cons (mulS ht hh)
    (List.Forall₂.cons (pt (-1)) (List.Forall₂.cons (pt (-1)) (List.Forall₂.cons (pt (-1)) List.Forall₂.nil))))))))))))))))))))))))))))))

#print axioms old_mul2_lo
#print axioms old_weighted_sound
end Old104Adapter
