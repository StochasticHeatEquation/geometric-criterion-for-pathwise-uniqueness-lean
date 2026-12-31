import Old104FieldWeightPlacement

noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Joint104.Literal.Width Joint104.Literal.Upstream Joint104.Literal.Cardinal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

theorem localX_between (r : Joint104.Literal.Local.Input) (g : boxDomain r) (u : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (r.x:ℝ)/1000000 ≤ localXReal r u ∧ localXReal r u ≤ (r.y:ℝ)/1000000 := by
  unfold boxDomain at g
  unfold localXReal
  split
  next h =>
    have hrx : r.x = 333333 := by omega
    have hry : (333334:ℝ) ≤ r.y := by exact_mod_cast (show 333334 ≤ r.y by omega)
    rw [hrx]
    push_cast
    have hd : 0 ≤ ((3:ℝ)*r.y-1000000)/3000000 := by linarith
    have hprod := mul_nonneg hd hu.1
    have hprod' := mul_le_mul_of_nonneg_left hu.2 hd
    constructor <;> linarith
  next h =>
    have hxy : (r.x:ℝ) ≤ r.y := by exact_mod_cast g.2.1.le
    have hd : 0 ≤ ((r.y:ℝ)-r.x)/1000000 := by positivity
    have hprod := mul_nonneg hd hu.1
    have hprod' := mul_le_mul_of_nonneg_left hu.2 hd
    exact ⟨by linarith,by linarith⟩

theorem old_shape_branch (r : Joint104.Literal.Local.Input) (g : boxDomain r) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (if decide (400000 ≤ r.x) then 10*((1/localXReal r u-1)/2)-13/2 else 1) =
      CertRows.shape (localXReal r u) := by
  obtain ⟨hlo,hhi⟩ := localX_between r g u hu
  unfold boxDomain at g
  by_cases hx : 400000 ≤ r.x
  · have hx' : (400000:ℝ) ≤ r.x := by exact_mod_cast hx
    have hx'' : (2:ℝ)/5 ≤ localXReal r u := by linarith
    simp only [hx,decide_true,ite_true,CertRows.shape]
    split
    next h =>
      rw [le_antisymm h hx'']
      norm_num
    next h => rfl
  · have hy : r.y ≤ 400000 := g.2.2.2.1.resolve_left hx
    have hy' : (r.y:ℝ) ≤ 400000 := by exact_mod_cast hy
    have hy'' : localXReal r u ≤ (2:ℝ)/5 := by linarith
    simp [hx,CertRows.shape,hy'']

private theorem realPositive {a : OldI} {x : ℝ} (h : inside (toI a) x) (hp : 0 < a.lo) : 0 < x := by
  have hp' : (0:ℝ) < a.lo := by exact_mod_cast hp
  exact (show (0:ℝ) < (a.lo:ℝ)/2^224 by positivity).trans_le h.1

/-- Concrete original boxMatrix coefficient: old 31 interval expressions,
literal 15 rows ×17 fields, exact original shape branch at every local
node. Its own boolean guard discharges every division's strict lower
bound and interval order. -/
theorem old_boxMatrix_field_mem (r : Joint104.Literal.Local.Input) (g : boxDomain r)
    {u v : OldI} {X Y : ℝ} (hu : inside (toI u) X) (hv : inside (toI v) Y)
    (hX : X ∈ Set.Icc (0:ℝ) 1) (hok : (boxMatrix r u v).1 = true)
    (j : Fin 15) (q : CertBatch.Q) :
    inside (toI (atI (((boxMatrix r u v).2)[j.val]?.getD []) (CertBatch.key q)))
      (CertBatch.w j (localXReal r X) (localYReal r Y) q) := by
  let z := clippedX r u
  let b := atNode r.lo r.hi 1000 v
  have hz := old_clippedX_mem r hu
  have hb := old_atNode_mem r.lo r.hi 1000 (by decide) hv
  change inside (toI z) (localXReal r X) at hz
  change inside (toI b) (localYReal r Y) at hb
  have hg : 0 < z.lo ∧ 0 < (delta Joint104.Literal.Fixed.one b).lo ∧
      0 < (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).lo ∧
      z.lo ≤ z.hi ∧ (delta Joint104.Literal.Fixed.one b).lo ≤ (delta Joint104.Literal.Fixed.one b).hi ∧
      (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).lo ≤
        (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z).hi :=
    of_decide_eq_true hok
  have ht : inside (toI (delta Joint104.Literal.Fixed.one b)) (1-localYReal r Y) := by
    unfold delta; rw [add_eq,neg_eq,one_eq]; exact sub_mem one_mem hb
  have hd : inside (toI (Joint104.Literal.Fixed.mul (delta (Joint104.Literal.Fixed.point 2) b) z))
      ((2-localYReal r Y)*localXReal r X) := by
    rw [mul_eq,delta,add_eq,point_eq,neg_eq]
    exact mul_mem (sub_mem (point_mem 2) hb) hz
  have hShape := old_shape_branch r g hX
  have H := old_weighted_sound z b (decide (400000≤r.x)) hz hb hg.1 hg.2.1 hg.2.2.1
    hg.2.2.2.2.1 hg.2.2.2.2.2 hShape
  exact old_expand_weight_sound H (realPositive hz hg.1).ne' (realPositive hd hg.2.2.1).ne'
    (realPositive ht hg.2.1).ne' j q

#print axioms old_shape_branch
#print axioms old_boxMatrix_field_mem
end Old104Adapter
