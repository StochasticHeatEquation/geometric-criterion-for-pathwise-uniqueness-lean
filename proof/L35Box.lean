import L35Orders
noncomputable section
namespace Old104Geometry
open CertDisc CertLiteral CertBoxes Unified.Local19 Unified.Theory06
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {r : Hist.Input} {c : Hist.Box} {b : Box}
def horizontal (r : Hist.Input) : ℝ := (hwidth r:ℝ)/(28*3000000)
def vertical (r : Hist.Input) : ℝ := (vwidth r:ℝ)/3200

theorem normalized (f : Fields r b) (h : Joint104.Literal.Local.valid r c) :
    X b = horizontal r ∧ Y b = vertical r := by
  have hx : 0 < hwidth r := h.2.2.2.1
  have hy : 0 < vwidth r := h.2.2.2.2.1
  unfold hwidth at hx
  unfold vwidth at hy
  unfold X Y Xlo Xhi horizontal hwidth vertical vwidth
  rw [← f.left,← f.right,← f.lo,← f.hi,min_comm 1224750, max_comm 1000000]
  have hh : max (3*r.x) 1000000 ≤ min (3*r.y) 1224750 := by omega
  rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_sub (show r.lo ≤ r.hi by omega)]
  norm_num
  constructor <;> ring

structure Geometry (p : LocalBox b) (r : Hist.Input) (c : Hist.Box) : Prop where
  original : Fields r b
  valid : Joint104.Literal.Local.valid r c
  mass : M b = (r.m:ℝ)/r.q
  nx : p.U.n = c.nx
  nb : p.V.n = c.nb
  hor : p.U.width/1.12 = horizontal r
  ver : p.V.width/3.2 = vertical r
  costX : p.U.cost = r.u
  costY : p.V.cost = r.v

theorem geometry (p : LocalBox b) (f : Fields r b)
    (h : Joint104.Literal.Local.valid r c) (hm : M b = (r.m:ℝ)/r.q) :
    Geometry p r c := by
  obtain ⟨hx,hy⟩ := normalized f h
  have hb := h.2.1
  have hxl := h.2.2.2.2.2.2.1
  have hyl := h.2.2.2.2.2.2.2.1
  have ha := least hb (by norm_num) hxl
  have hd := least hb (by norm_num) hyl
  have ax := p.minX
  have ay := p.minY
  rw [hm,hx,← mul_div_assoc] at ax
  rw [hm,hy,← mul_div_assoc] at ay
  norm_num [horizontal,vertical,hwidth,vwidth] at ax ay ha hd
  have xn : p.U.n = c.nx := ax.unique ha
  have yn : p.V.n = c.nb := ay.unique hd
  refine ⟨f,h,hm,xn,yn,?_,?_,?_,?_⟩
  · rw [Panel.width,p.uhi,p.ulo,←sub_div]; exact hx
  · rw [Panel.width,p.vhi,p.vlo,←sub_div]; exact hy
  · exact cost (by rw [xn]; exact h.2.2.2.2.2.2.2.2.1) (by rw [xn];exact le_trans (by decide : 1 ≤ 3) hxl.1)
  · exact cost (by rw [yn]; exact h.2.2.2.2.2.2.2.2.2.1) (by rw [yn];exact le_trans (by decide : 1 ≤ 3) hyl.1)

theorem atBox {i : Fin 35} (p : LocalBox (box i))
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r)
    (hc : Joint104.Literal.boxes[i.val]? = some c)
    (hm : M (box i) = (r.m:ℝ)/r.q) : Geometry p r c :=
  geometry p (fields i hr) (validity hr hc) hm

#print axioms normalized
#print axioms geometry
#print axioms atBox
end Old104Geometry
end
