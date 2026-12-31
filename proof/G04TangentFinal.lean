import G04TangentColumns
import L18A21Endpoint

noncomputable section
namespace L18Link19.Direct.TangentProof
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open Theory01.Usage Theory01.Framing Theory01.Panel49
open SHEUnified.Group24 Unified.Theory07
open Unified.Theory02 (Row evalRow)
open L29Grid CertBoxes
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1024
attribute [local irreducible] Joint104.Shift.evaluate Joint104.Shift.column Joint104.Power.power?

theorem box_edges (i : Fin 35) :
    Angular.edges[(box i).id]? = some (some ((box i).lo,(box i).hi)) := by
  fin_cases i <;> decide +kernel

theorem tangentRows_from_power (H : PowerSound) : TangentRows := by
  intro i c hc hbox hend spec hne l u x y g r cs p hedge hx hy hf ax ay he hp
  have heq : Angular.edges[(box i).id]? = some (some (l,u)) := by
    simpa only [spec,Base.spec,hbox] using hedge
  have ee := Option.some.inj (Option.some.inj ((box_edges i).symm.trans heq))
  have xj : x.out.j = l := congrArg Prod.fst hx.1.key
  have yj : y.out.j = u := congrArg Prod.fst hy.1.key
  have xf : x.out.family = spec.family.toNat := congrArg Prod.snd hx.1.key
  have yf : y.out.family = spec.family.toNat := congrArg Prod.snd hy.1.key
  have hxg : Angular.family x.out.family = some g := by rw [xf]; exact hf
  have lo : L29Rows.bottom i = index (converted x).angle.j := by
    unfold L29Rows.bottom index
    change ((box i).lo:ℝ)/1000 = (x.out.j:ℝ)/1000
    have e : (box i).lo = l := congrArg Prod.fst ee
    rw [xj,e]
  have hi : L29Rows.top i = index (converted y).angle.j := by
    unfold L29Rows.top index
    change ((box i).hi:ℝ)/1000 = (y.out.j:ℝ)/1000
    have e : (box i).hi = u := congrArg Prod.snd ee
    rw [yj,e]
  obtain ⟨hxd,hyd,hxq,hyq,s,hs,hcl,hm,hmC⟩ := selected_mem H he hp
  let C := max (R7Shift.charge s (((Shift.bound x).n:ℝ)/(Shift.bound x).d) ((l:ℝ)/1000))
      (R7Shift.charge s (((Shift.bound y).n:ℝ)/(Shift.bound y).d) ((u:ℝ)/1000))
  let a := coefficientRow g (((Shift.bound x).e:ℝ)/(Shift.bound x).q)
      (((Shift.bound y).e:ℝ)/(Shift.bound y).q) s C
  have hq := ax.2.1
  refine ⟨s,a,lo,hi,hs,?_,?_,?_⟩
  · intro hz
    have ll : l=0 := by
      rw [lo] at hz
      change (x.out.j:ℝ)/1000 = 0 at hz
      rw [xj,div_eq_zero_iff] at hz
      exact_mod_cast hz.resolve_right (by norm_num)
    exact hcl ll
  · intro Y
    rw [exact_row]
    rw [lo,hi]
    simp only [converted,oldAngle,key,hxg,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,index,N,Shift.bound,xj,yj,C]
  · intro j
    exact lower_real (column_mem hq hxq hyq hm hmC j)

#print axioms box_edges
#print axioms tangentRows_from_power
end L18Link19.Direct.TangentProof
end
