import Unified.Theory05.Raw

noncomputable section
namespace Theory05.Table
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def phi : ℕ := 10755462602894080930855595780475234030867958995870783190309622192978

structure Angle where
  j : ℕ
  family : ℕ
  n : ℕ
  nd : ℕ
  a : ℕ
  ad : ℕ
  s : ℕ

def Scalar (x : Angle) : Prop :=
  x.j ≤ 500 ∧ 0 < x.n ∧ 0 < x.nd ∧ 0 < x.ad ∧
  (if x.s = 0 then x.a * x.nd < x.n * x.ad else
   0 < x.j ∧ 0 < x.a ∧
   (x.a * x.nd) ^ (1000+x.j) * (phi * x.s) ^ x.j <
   (x.n * x.ad) ^ (1000+x.j) * (2^277) ^ x.j)

def mag (x : Interval) := max x.lo.natAbs x.hi.natAbs
def sizeAt (m : ℕ) (p : Triple Interval) :=
  max (mag p.a) (max (m*mag p.b) (m*m*mag p.c))
def degree (m : ℕ) (ps : List Node) :=
  bits (greatest (ps.map fun z => max (sizeAt m z.1) (sizeAt m z.2)))

def result (x : Angle) (m : ℕ) (ps : List Node) (f : ℕ → ℕ) : Prop :=
  let d := degree m ps
  let vs := (List.range (2*m+1)).map fun (i : ℕ) => ps.map (value d ((i : ℤ)-m))
  let V := greatest (vs.map greatest)
  let b := bits V
  0 < x.ad ∧ if x.j*V = 0 then
    x.a*2^281 = x.ad*2^d*V ∧ x.s = 0
  else
    x.a*2^281 = x.ad*2^d*2^b ∧
    x.s = reflected (vs.map fun row => trap (row.map (weight f b)))

theorem scalar_real {x : Angle} (h : Scalar x) :
    scalar x.j ((x.a:ℝ)/x.ad) ((x.n:ℝ)/x.nd) ((phi:ℝ)/2^224) x.s := by
  obtain ⟨_,_,hn,ha,ht⟩ := h
  have hn' : (0:ℝ) < x.nd := by exact_mod_cast hn
  have ha' : (0:ℝ) < x.ad := by exact_mod_cast ha
  unfold scalar
  split
  · next hs =>
      rw [ite_eq_left hs] at ht
      rw [div_le_div_iff₀ ha' hn']
      exact_mod_cast ht.le
  · next hs =>
      rw [ite_eq_right hs] at ht
      have h' : ((x.a:ℝ)*x.nd) ^ (1000+x.j) * ((phi:ℝ)*x.s) ^ x.j ≤
          ((x.n:ℝ)*x.ad) ^ (1000+x.j) * ((2:ℝ)^277) ^ x.j := by
        exact_mod_cast ht.2.2.le
      rw [mul_pow, mul_pow (x.n:ℝ)] at h'
      rw [show (phi:ℝ)/2^224*x.s/2^53 = (phi:ℝ)*x.s/2^277 by
        ring,
        div_pow, div_pow, div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h']

private theorem scale_real {x : Angle} {d v : ℕ} (ha : 0 < x.ad)
    (h : x.a * 2^281 = x.ad * 2^d * v) :
    (x.a:ℝ)/x.ad = unitAt d * v := by
  have he : (x.a:ℝ)*2^281 = (x.ad:ℝ)*2^d*v := by exact_mod_cast h
  unfold unitAt
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  linarith only [he]

theorem operand_real {x m xs f} (h : result x m (xs.map Sample.q) f) :
    operand x.j (degree m (xs.map Sample.q)) m xs f ((x.a:ℝ)/x.ad) x.s := by
  let d := degree m (xs.map Sample.q)
  let V := peak d m (xs.map Sample.q)
  have he : greatest ((((List.range (2*m+1)).map fun (i : ℕ) =>
      (xs.map Sample.q).map (value d ((i:ℤ)-m))).map greatest)) = V := by
    simp only [V,peak,shifts,List.map_map,Function.comp_def]
  unfold result at h
  dsimp only at h
  rw [he] at h
  unfold operand
  dsimp only
  split
  · next hz =>
      rw [ite_eq_left hz] at h
      exact ⟨scale_real h.1 h.2.1,h.2.2⟩
  · next hz =>
      rw [ite_eq_right hz] at h
      refine ⟨?_,h.2.2.trans ?_⟩
      · simpa only [Nat.cast_pow,Nat.cast_ofNat] using
          (scale_real (x := x) (d := d) (v := 2^bits V) h.1 h.2.1)
      · simp only [total,shifts,List.map_map,Function.comp_def,d,V]
        rfl

#print axioms scalar_real
#print axioms operand_real
end Theory05.Table
