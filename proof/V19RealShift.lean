import V19RealPowers
import V19RealExp2
import V19RealSpan

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 760000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

set_option maxRecDepth 4096

theorem shift_expr (a b : ℝ) (k : Fin 20) :
    (1/(a+b))^6 * (a*(1/(a+b)))^(19-k.val) * (b*(1/(a+b)))^k.val *
      (Nat.choose 19 k.val:ℝ) =
    b^k.val * a^(19-k.val) * (Nat.choose 19 k.val:ℝ) / (a+b)^25 := by
  have h : 6 + (19-k.val) + k.val = 25 := by omega
  rw [mul_pow,mul_pow,div_eq_mul_inv _ ((a+b)^25),← inv_pow]
  have e : ((a+b)⁻¹)^25 = ((a+b)⁻¹)^6 * ((a+b)⁻¹)^(19-k.val) * ((a+b)⁻¹)^k.val := by
    rw [←pow_add,←pow_add,h]
  rw [e,one_div]
  ring

theorem times_terms {A B : I} {a b : ℝ}
    (ha : Holds A a) (hb : Holds B b)
    (hp : 0 < (Fixed.add A B).lo) (k : Fin 20) :
    let d := Fixed.add A B
    let iv := Fixed.divide Fixed.one d
    let q := (Width.powerRow iv 7).headD Fixed.one
    let xs := productsFrom (Fixed.mul A iv) q 20
    let ys := (Width.powerRow (Fixed.mul B iv) 20).reverse
    let terms := (xs.zip ys).zipIdx.map fun t =>
      Fixed.mul (Fixed.mul t.1.1 t.1.2) (Fixed.point (Width.choose t.2))
    ∃ z, terms[k.val]? = some z ∧
      Holds z (b^k.val * a^(19-k.val) * (Nat.choose 19 k.val:ℝ) / (a+b)^25) := by
  let iv := Fixed.divide Fixed.one (Fixed.add A B)
  let q := (Width.powerRow iv 7).headD Fixed.one
  have hi : Holds iv (1 / (a+b)) := Holds.one.quo (ha.add hb) hp
  obtain ⟨q',hq,hr⟩ := (power_any hi 7).2 0 (by decide)
  have hu : Holds q ((1/(a+b))^6) := by
    rw [show q = q' from head_at hq _]
    exact hr
  obtain ⟨x,hx,mx⟩ := (products_any (ha.mul hi) hu 20).2 k.val k.isLt
  have ps := power_any (hb.mul hi) 20
  obtain ⟨y,hy,my⟩ := ps.2 (19-k.val) (by omega)
  have rv : (Width.powerRow (Fixed.mul B iv) 20).reverse[k.val]? = some y := by
    rw [List.getElem?_reverse (by rw [ps.1];exact k.isLt),ps.1]
    exact hy
  rw [show 20-1-(19-k.val) = k.val by omega] at my
  have mc : Holds (Fixed.point (Width.choose k.val)) (Nat.choose 19 k.val:ℝ) := by
    rw [choose_eq]; simpa only [Int.cast_natCast] using Holds.point (Nat.choose 19 k.val)
  have h := ((mx.mul my).mul mc)
  rw [← shift_expr]
  refine ⟨_,?_,h⟩
  rw [List.getElem?_map,List.getElem?_zipIdx,zip_at hx rv,Option.map_some,Option.map_some,Nat.zero_add]

theorem shift_term {a t : I} {v s : ℝ} (hA : Holds a v)
    (ht : Holds t (Real.exp s)) (hp : 0 < (shiftTerms a t).1.lo)
    (k : Fin 20) : ∃ z, (shiftTerms a t).2[k.val]? = some z ∧
      Holds z (shifted v k s) :=
  times_terms (Holds.one.sub hA) (hA.mul ht) hp k

theorem H_physical (i : Fin 55) (v : Fin 22) (k : Fin 20) (p : JointRow)
    {panel : Product.Panel} {r : Literal.Block.Slice}
    (h : Product.HFactor i v k (joint p) panel r) :
    (project (Product.hInterval i v k (joint p))).contains
      (shifted (Unified.Local19.amplitudeNode i v) k (actualL.rule.jointNode p)) := by
  obtain ⟨x,t,_,_,hx,ht,_,_,_,_,_,_,hd,_⟩ := h
  have ex : Cardinal.node 22 v = x := by
    rw [Cardinal.nodes,List.getElem?_map,List.getElem?_range v.isLt,Option.map_some] at hx
    exact Option.some.inj hx
  subst x
  have htime := exp_time (joint_position p ht) (List.mem_of_getElem? ht)
  obtain ⟨z,hz,mem⟩ := shift_term (amp_at i v) htime hd k
  simp only [Product.hInterval,hx,ht,Option.getD_some,hz]
  exact as_grid mem

#print axioms H_physical
end V19Receipt
