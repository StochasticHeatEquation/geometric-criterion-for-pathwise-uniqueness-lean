import L18A20Decode
import L18A20Semantic
import L18A20Support

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open CertTree CertConversion CertLiteral SHEUnified.R1
open MeasureTheory SHEUnified.Group24
open Unified.Theory07 (Density)
open Joint104.Literal.Lanes (Plan Leaf atLayer)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

namespace Direct

/- Primary semantic route. Its inputs name only the old arithmetic and the
   relevant real estimates. Neither RationalPass nor a table equality is used. -/
open SHEUnified.Group24
open L29Grid
open Theory01.Panel49 (ChoiceWords)
open Unified.Theory02 (evalRow)

def atEndpoint (x : Angular.Entry) :=
  let u := converted x
  R7Shift.Endpoint u.key.a u.key.B u.key.l u.key.b u.key.w
    (index u.angle.j) (N u.angle) u.eps

def represented (i : Fin 35) (f : ℕ → ℤ) :=
  ∃ c, SoundColumn (L29Rows.bottom i) (L29Rows.top i) c ∧
    ∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ c j

/-- The shift interface is an enclosure of coefficients, never an inequality
    on a particular density. It uses the EXACT selected trial pair. -/
def tangentCoefficients (i : Fin 35) (x y : Angular.Entry) (f : ℕ → ℤ) :=
  let k := (converted x).key
  let L := (converted x).angle
  let H := (converted y).angle
  let e := (converted x).eps
  let e' := (converted y).eps
  ∃ (s : ℚ) (c : Unified.Theory02.Row),
    L29Rows.bottom i = index L.j ∧ L29Rows.top i = index H.j ∧
    0 < (s:ℝ) ∧ (L29Rows.bottom i = 0 → N L ≤ (s:ℝ)) ∧
    (∀ Y, evalRow c Y =
      (1-max (e:ℝ) (e':ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
      (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
      max (R7Shift.charge s (N L) (L29Rows.bottom i))
          (R7Shift.charge s (N H) (L29Rows.top i))*Y 0) ∧
    ∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ c j

structure RowInputs : Prop where
  endpoint : ∀ (address : Pair) (x : Angular.Entry), Base.OperandAt address x →
    atEndpoint x
  basic : ∀ (i : Fin 35) (c : ChoiceWords), c ∈ specs → c.1 = (box i).id →
    Angular.Endpoints c → (Base.spec c).family = -1 →
    ∀ f, Base.plain (Base.spec c) = some f →
      ∃ (a : Unified.Theory02.Row) (F : Unified.Theory02.Row → ℝ),
        L29Rows.Rule (L29Rows.bottom i) (L29Rows.top i) F ∧
        (∀ Y, evalRow a Y = F Y) ∧ (∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ a j)
  shifted : ∀ (i : Fin 35) (c : ChoiceWords), c ∈ specs → c.1 = (box i).id →
    Angular.Endpoints c →
    let spec := Base.spec c
    spec.family ≠ -1 →
    ∀ l u x y g r cs p, Angular.edges[spec.box]? = some (some (l,u)) →
      Base.OperandAt (l,spec.family.toNat) x → Base.OperandAt (u,spec.family.toNat) y →
      Angular.family spec.family.toNat = some g → Angular.Allowed x g → Angular.Allowed y g →
      Shift.evaluate l u g (Shift.bound x) (Shift.bound y) r = some cs →
      cs[spec.choice]? = some p →
      tangentCoefficients i x y (fun j => (Shift.column g (Shift.bound x) (Shift.bound y) p j).lo)

theorem keyAllowed {x : Angular.Entry} {g : Angular.Family}
    (keyAt : Angular.family x.out.family = some g) (h : Angular.Allowed x g) :
    let k := (converted x).key
    0 ≤ k.bare.b ∧ k.bare.b < 1 ∧ -1 < (k.w:ℝ) ∧ 0 < k.bare.lam := by
  obtain ⟨_,hq,hb,hbq,hw,hl,_⟩ := h
  have q : (0:ℝ) < g.q := by exact_mod_cast hq
  simp only [converted,key,keyAt,L29Grid.Key.bare,Rat.cast_div,Rat.cast_intCast]
  refine ⟨div_nonneg (by exact_mod_cast hb) q.le,?_,?_,div_pos (by exact_mod_cast hl) q⟩
  · rw [div_lt_iff₀ q,one_mul]; exact_mod_cast hbq
  · rw [lt_div_iff₀ q,neg_one_mul]; exact_mod_cast hw

theorem computed (H : RowInputs) {i : Fin 35} {c : ChoiceWords}
    (hc : c ∈ specs) (boxEq : c.1 = (box i).id) (ends : Angular.Endpoints c)
    {f : ℕ → ℤ} (h : Base.Computed (Base.spec c) f) :
    represented i f := by
  unfold Base.Computed at h
  split at h
  · rename_i ordinary
    obtain ⟨a,F,rule,eq,low⟩ := H.basic i c hc boxEq ends ordinary f h
    exact ⟨a,.basic rule eq,low⟩
  · rename_i shifted
    obtain ⟨l,u,x,y,g,r,cs,p,edges,left,right,loc,ax,ay,eval,sel,rfl⟩ := h
    obtain ⟨s,a,lo,hi,pos,h0,item,low⟩ :=
      H.shifted i c hc boxEq ends shifted l u x y g r cs p edges left right loc ax ay eval sel
    have sameX : x.out.family = (Base.spec c).family.toNat :=
      congrArg Prod.snd left.1.key
    have sameY : y.out.family = (Base.spec c).family.toNat :=
      congrArg Prod.snd right.1.key
    have same : (converted y).key = (converted x).key :=
      congrArg key (sameY.trans sameX.symm)
    have he := H.endpoint _ _ left
    have hf := H.endpoint _ _ right
    unfold atEndpoint at he hf
    dsimp only at he hf
    rw [same] at hf
    obtain ⟨b,b',w,hL⟩ := keyAllowed (by rw [sameX];exact loc) ax
    exact ⟨a,.angular _ _ _ _ _ s lo hi b b' w hL he hf pos h0 item,low⟩

theorem baseValid (a : Evidence) (S : Support) (H : RowInputs) (i : Fin 35)
    {n : ℝ → ℝ} {β : ℝ} (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    (hl : L29Rows.bottom i ≤ β) (hu : β ≤ L29Rows.top i) :
    L29Dual.Valid n β (base (decodedBox a i)) := by
  intro row mem
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
  rw [base_at]
  by_cases used : ((decodedBox a i).box,k.val) ∈ Theory01.Framing.keys
  · obtain ⟨j,hj⟩ := List.getElem?_of_mem used
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    rw [Theory01.Framing.keys,List.length_map,complete.specs] at lt
    obtain ⟨c,s,v,rec0,_,ht,⟨ends,e,_,_,f,hf,hfloor⟩,_⟩ := S.support j lt
    rw [Theory01.Framing.keys,List.getElem?_map,rec0.choice] at hj
    have addr : (c.1,c.2.1) = ((decodedBox a i).box,k.val) := Option.some.inj hj
    rw [addr] at ht
    rw [ht]
    have eq : c.1 = (box i).id := (congrArg Prod.fst addr).trans (box_id a i)
    obtain ⟨col,proof,low⟩ := computed H (List.mem_of_getElem? rec0.choice) eq ends hf
    exact floor_bound hn hm hl hu proof low (e := e) (fun j => (hfloor j).1)
  · have zero := absent_zero _ used
    simp [evalRow,L29Rows.castRow,zero]

#print axioms keyAllowed
#print axioms computed
#print axioms baseValid
end Direct
end L18Link19
end
