import ShapeBasis8

noncomputable section
namespace L29Shape
open CertBoxes CertLiteral L29Dual Finset MeasureTheory
open Unified.Theory06 Unified.Theory07 SHEUnified.Group24
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Arguments of the final scalar expression in paper order.
def body (d c k a p α m r u D C U V G T H : ℝ)
    (RS RBsum RJ RP RDS RDF RDJ RDP : ℝ) (q : Fin 8 → ℝ) :=
  let l : ℝ := 119/100
  let N := fun (i : ℕ) (j : Fin 8) => (17/25:ℝ)*d^i*q j
  a*RS+k*d*RDS + r*(N 1 0+N 2 1) +
    (1-m/c)*RBsum/2-r*N 1 2-d*u/(2*c)*RDF +
    C*(a*RJ+k*d*RDJ)+(c*l^2*C-2*c*l*D+U/2)*RJ+α*p*r*N 0 3 +
    r*C*(α*p*N 0 3-(α+p)*N 1 4+N 2 5)-2*α*V*(p*N 0 3-N 1 4) +
    G*(a*RP+k*d*RDP)+((1+c)*T-c*G)*RP/2 +
    r*G*(N 2 7-p*N 1 6)+α*H*N 1 6

def functional (α j : ℝ) (n : ℝ → ℝ) (S B F₀ J P₀ : ℝ → ℝ)
    (q : Fin 8 → ℝ → ℝ) (v : ℝ) :=
  let d := α-j
  let β := j-1
  let k := (3-α)/(2*d)
  let x := (2*k+1)⁻¹
  let y := R7Support.vec n β
  let R := fun f => transform x β f v
  body d (d/(1-β)) k (k+sigma x k) (α-1) α (avg n (fun t => t^2))
    (y 1) (y 4) (y 5) (y 6) (y 14) (y 8) (y 9) (y 11) (y 12)
    (R S) (R (B+F₀)) (R J) (R P₀)
    (R (CertSign.D S)) (R (CertSign.D F₀)) (R (CertSign.D J)) (R (CertSign.D P₀))
    (fun t => q t v)

def valP (r : Row) (j : ℕ) :=
  if j = 19 then r 13 else if j = 20 then r 14 else expand false r j

theorem algebra (z d a k p α : ℝ) (hd : 0 < d) (hz : 0 < z)
    (f Y : Row) (h0 : Y 0 = 1) (h7 : Y 7 = Y 1*Y 6) (h10 : Y 10 = Y 1*Y 9) :
    (∑ j ∈ range 19, valP (CertRows.P z d a k p α f) j * Y j) =
    z * body d (d/z) k a p α (Y 3+Y 4) (Y 1) (Y 4) (Y 5) (Y 6) (Y 14) (Y 8)
      (Y 9) (Y 11) (Y 12) (f 0) (f 1+f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
      (fun t => f (9+t.val)) := by
  norm_num [sum_range_succ,valP,expand,Unified.Theory06.slot,CertRows.P,body,h0,h7,h10]
  field_simp
  ring

def DualStatement : Prop :=
  ∀ (i : Fin 35) (x β v : ℝ), CertSign.InBox (box i) x β → (2-β)*x+β ≤ 1 →
    UnitPt v → ∀ n, Density n → Integrable (fun t => n t*t^2) →
    P (box i) x β v 19 < 0 ∧ P (box i) x β v 20 < 0 ∧
    (∑ j ∈ range 19, P (box i) x β v j * R7Support.vec n β j) ≤ -(1/2^28)

theorem from_record (r : Record) : DualStatement :=
  fun i _ _ _ h hp hv _ hn hm => cert_dual r i h hp hv hn hm

theorem drift_eq (i : Fin 35) (α j : ℝ) (v : ℝ) (hv : UnitPt v) (n : ℝ → ℝ)
    (hd : 0 < α-j)
    (k x β : ℝ) (hk : k = (3-α)/(2*(α-j))) (hx : x = (2*k+1)⁻¹) (hb : β = j-1)
    (h : CertSign.InBox (box i) x β) (ed : (2-β)*x = α-j) (ep : (2-β)*x+β = α-1)
    (ek : (1/x-1)/2 = k) (es : CertRows.shape x = k+sigma x k) :
    let b := box i
    (∑ t ∈ range 19, P b x β v t * R7Support.vec n β t) =
      (1-β)*functional α j n (CertSign.poly (c b 0)) (CertSign.poly (c b 1))
        (CertSign.poly (c b 2)) (CertSign.poly (c b 3)) (CertSign.poly (c b 4)) (Q b) v := by
  intro b
  let y := R7Support.vec n β
  let f := F b v x β
  have hz : 0 < 1-β := by linarith [(CertSign.domain i i.isLt h).2.2]
  have coeff : packed b x β v = CertRows.P (1-β) (α-j) (k+sigma x k) k (α-1) α f := by
    funext t
    unfold packed CertStream.row CertRows.coeff
    dsimp only
    rw [ep,ed,ek,es,show 1+(α-1) = α by ring]
    rfl
  change (∑ t ∈ range 19, valP (packed b x β v) t * y t) = _
  rw [coeff,algebra _ _ _ _ _ _ hd hz f y rfl rfl rfl]
  have hm : y 3 + y 4 = avg n (fun t => t^2) := sub_add_cancel _ _
  have hl : (fun t : Fin 8 => f (9+t.val)) = (fun t => Q b t v) :=
    funext fun t => lastEight b t v x β
  have hf (t : Fin 9) : f t.val = transform x β (Afun b t) v := firstNine b t v x β
  have ha := transform_add (CertSign.smooth (c b 1)) (CertSign.smooth (c b 2)) i i.isLt h hv
  rw [hm,hl]
  have hb' : f 1+f 2 = transform x β (CertSign.poly (c b 1)+CertSign.poly (c b 2)) v := by
    rw [ha]
    exact congrArg₂ (· + ·) (hf 1) (hf 2)
  rw [hb',show f 0 = transform x β (Afun b 0) v from hf 0,
    show f 3 = transform x β (Afun b 3) v from hf 3,
    show f 4 = transform x β (Afun b 4) v from hf 4,
    show f 5 = transform x β (Afun b 5) v from hf 5,
    show f 6 = transform x β (Afun b 6) v from hf 6,
    show f 7 = transform x β (Afun b 7) v from hf 7,
    show f 8 = transform x β (Afun b 8) v from hf 8]
  subst β
  subst x
  subst k
  rfl

def ShapeStatement (α j : ℝ) : Prop :=
  let β := j-1
  let k := (3-α)/(2*(α-j))
  let x := (2*k+1)⁻¹
  ∃ (S B F₀ J P₀ : Polynomial ℝ) (q : Fin 8 → ℝ → ℝ),
    S.natDegree ≤ 17 ∧ B.natDegree ≤ 17 ∧ F₀.natDegree ≤ 17 ∧ J.natDegree ≤ 17 ∧
    P₀.natDegree ≤ 17 ∧ (asFun J) 0 = 0 ∧ Quotients (asFun S) (asFun B) (asFun J) (asFun P₀) q ∧
    ∀ v, UnitPt v → ∀ n, Density n → Integrable (fun t => n t*t^2) →
      0 ≤ transform x β (asFun J) v ∧
      0 < min (transform x β (asFun S) v) (transform x β ((asFun S)+(asFun P₀)) v) ∧
      (1-β)*functional α j n (asFun S) (asFun B) (asFun F₀) (asFun J) (asFun P₀) q v ≤ -(1/2^28)

theorem certificate_shape (dual : DualStatement) {α j : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    ShapeStatement α j := by
  let k := (3-α)/(2*(α-j))
  let x := (2*k+1)⁻¹
  let β := j-1
  obtain ⟨hl,hr,h0,hcap,ed,ep,ek,es⟩ := parameter ha hu hj hj' hk hk'
  obtain ⟨i,hi,hbox⟩ := CertSign.complete_sign.1 x β hl hr h0 hcap
  let t : Fin 35 := ⟨i,hi⟩
  let b := box i
  have hp : (2-β)*x+β ≤ 1 := ep.trans_le (by linarith)
  have hd : 0 < α-j := by linarith
  have hs := CertSign.cert_sign i hi
  unfold ShapeStatement
  dsimp only
  refine ⟨poly17 b 0,poly17 b 1,poly17 b 2,poly17 b 3,poly17 b 4,Q b,
    degree b 0,degree b 1,degree b 2,degree b 3,degree b 4,?_⟩
  simp only [poly_value]
  refine ⟨?_,quotient_spec t,?_⟩
  · rw [cJ]; exact hs.1
  intro v hv n hn hm
  obtain ⟨h19,h20,hdrift⟩ := dual t x β v hbox hp hv n hn hm
  have eh := drift_eq t α j v hv n hd k x β rfl rfl rfl hbox ed ep ek es
  refine ⟨?_,?_,eh.ge.trans hdrift⟩
  · rw [cJ]
    exact (hs.2.2 x β hbox hp v hv).2
  · change (-1)*F b v x β 0 < 0 at h19
    change (-1)*F b v x β 0+(-1)*F b v x β 4 < 0 at h20
    rw [transform_add (CertSign.smooth (c b 0)) (CertSign.smooth (c b 4)) i hi hbox hv]
    have he0 : F b v x β 0 = transform x β (CertSign.poly (c b 0)) v := firstNine b 0 v x β
    have he4 : F b v x β 4 = transform x β (CertSign.poly (c b 4)) v := firstNine b 4 v x β
    rw [he0] at h19 h20
    rw [he4] at h20
    exact lt_min (by linarith only [h19]) (by linarith only [h20])

#check certificate_shape
#print axioms drift_eq
#print axioms certificate_shape
end L29Shape
