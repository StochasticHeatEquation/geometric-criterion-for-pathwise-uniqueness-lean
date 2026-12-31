import VCPolySource
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Old104Adapter Joint104.Literal.Local

theorem least_real {a b p q n : ℕ} (hb : 0 < b) (hq : 0 < q) (h : least a b p q n) :
    IsLeast {i | CertLiteral.Good ((a:ℝ)/b) ((p:ℝ)/q) i} n := by
  obtain ⟨hl,hu,hc,hf⟩ := h
  have eq (i : ℕ) :
      (a:ℝ)/b*((p:ℝ)/q)^i ≤ 1/10^6 ↔ 10^6*a*p^i ≤ b*q^i := by
    rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_comm _ ((10:ℝ)^6),← mul_assoc]
    norm_cast
  refine ⟨⟨hl,hu,(eq n).mpr hc⟩,?_⟩
  intro i hi
  by_contra! ht
  exact (hf i (List.mem_range.mpr ht) hi.1).not_ge ((eq i).mp hi.2.2)

theorem good_geometry {a : Input} {row : Row} {b : Joint104.Literal.Box}
    (hg : Good row a b) :
    ∃ p : CertDisc.LocalBox (toBox row), p.U.n = b.nx ∧ p.V.n = b.nb := by
  have hm := good_M hg
  obtain ⟨_,ex,ey,el,eh,_,hv,_⟩ := hg
  obtain ⟨_,hq,_,hx,hy,_,lx,ly,_⟩ := hv
  have hx' : Xlo (toBox row) < Xhi (toBox row) := by
    simp only [Xlo,Xhi,toBox,ex,ey]
    omega
  have hy' : (toBox row).lo < (toBox row).hi := by
    simp only [toBox,el,eh]
    omega
  have minx := least_real hq (by decide) lx
  have miny := least_real hq (by decide) ly
  have rx : CertLiteral.X (toBox row) =
      ((25*(min (3*a.y) 1224750 - max (3*a.x) 1000000) : ℕ):ℝ) / (↑(28*3000000:ℕ):ℝ) := by
    have ht : max (3*a.x) 1000000 ≤ min (3*a.y) 1224750 := by omega
    simp only [CertLiteral.X,Xlo,Xhi,toBox,ex,ey,min_comm 1224750,max_comm 1000000,
      Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat]
    ring
  have ry : CertLiteral.Y (toBox row) = (↑(a.hi-a.lo:ℕ):ℝ) / (↑(3200:ℕ):ℝ) := by
    simp only [CertLiteral.Y,toBox,el,eh,Nat.cast_sub (by omega : a.lo ≤ a.hi),Nat.cast_ofNat]
    ring
  have ax : (Xlo (toBox row):ℝ) < Xhi (toBox row) := by exact_mod_cast hx'
  have ay : ((toBox row).lo:ℝ) < (toBox row).hi := by exact_mod_cast hy'
  have hn : 3 ≤ b.nx := lx.1
  have hn' : 3 ≤ b.nb := ly.1
  refine ⟨⟨⟨_,_,b.nx,div_lt_div_of_pos_right ax (show (0:ℝ)<3000000 by norm_num),by omega⟩,
    ⟨_,_,b.nb,div_lt_div_of_pos_right ay (show (0:ℝ)<1000 by norm_num),by omega⟩,
    rfl,rfl,rfl,rfl,?_,?_⟩,rfl,rfl⟩
  · rw [hm,rx,← mul_div_assoc]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using minx
  · rw [hm,ry,← mul_div_assoc]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using miny

theorem source_points {a : Input} {row : Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (hg : Good row a b) (hs : Joint104.Control.Source a row b d)
    (p : CertDisc.LocalBox (toBox row)) (z : ℝ) :
    localXReal a z = p.U.lo + (p.U.hi - p.U.lo)*z ∧
    localYReal a z = p.V.lo + (p.V.hi - p.V.lo)*z := by
  obtain ⟨_,ex,ey,el,eh,_⟩ := hg
  obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := source_fields hs
  have hy := hd.2.2.1
  rw [p.ulo,p.uhi,p.vlo,p.vhi]
  simp only [localXReal,localYReal,Xlo,Xhi,toBox,ex,ey,el,eh,
    min_eq_right (by omega : 3*a.y ≤ 1224750)]
  constructor
  · split
    · rw [max_eq_left (by omega : 3*a.x ≤ 1000000)]
      push_cast
      ring
    · rw [max_eq_right (by omega : 1000000 ≤ 3*a.x)]
      push_cast
      ring
  · ring

end Old104Bernstein
