import L18A21Parameters

noncomputable section
namespace L18Link19.Delivery
open Joint104 SHEUnified.R1
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertTree CertStream CertConversion CertAmp CertPaper CertOrdered CertBoxes
theorem origin_unique {i : Fin 35} (x y : Origin i) : x = y := by
  obtain ⟨b,r,m,s,l,hb,hr,hm,_,_,hs,hl,_,_,_,_⟩ := x
  obtain ⟨b',r',m',s',l',hb',hr',hm',_,_,hs',hl',_,_,_,_⟩ := y
  have eb := Option.some.inj (hb'.symm.trans hb)
  have er := Option.some.inj (hr'.symm.trans hr)
  have em := Option.some.inj (hm'.symm.trans hm)
  have el := Option.some.inj (hl'.symm.trans hl)
  subst b' r' m' l'
  have es := Option.some.inj (hs'.symm.trans hs)
  subst s'
  rfl

theorem from_record {i : Fin 35} (hrc : ScalarRecord i.val (datum i)) :
    ∃ o : Origin i, o = origin i := by
  obtain ⟨b,r,m,s,l,hb,hr,hm,id,good,src,first,hz,ht,hp,str⟩ := hrc
  exact ⟨⟨b,r,m,s,l,hb,hr,hm,id,good,src,first,hz,ht,hp,str⟩,origin_unique _ _⟩

structure Inputs : Prop where
  catalog : Direct.CatalogRest
  tangent : Direct.TangentRows
  zero : ∀ i : Fin 35, ZeroInputs (origin i)
  parameter : ∀ i : Fin 35, ParameterInputs (origin i)

theorem inputs_at (h : Inputs) {i : Fin 35} (o : Origin i) :
    ZeroInputs o ∧ ParameterInputs o := by
  rw [origin_unique o (origin i)]
  exact ⟨h.zero i,h.parameter i⟩

theorem controls (h : Inputs) (i : Fin 35) (hrc : ScalarRecord i.val (datum i)) :
    Old104Semantic.ScalarRootTests (localBox21 i) V19Receipt.table (treeFor (datum i)) := by
  obtain ⟨o,eq⟩ := from_record hrc
  obtain ⟨zero,pos⟩ := inputs_at h o
  exact link_controls i o (by rw [eq]; exact same_M i)
    (stamped_bounds o zero (amplitude_complete o pos))

#print axioms origin_unique
#print axioms from_record
#print axioms inputs_at
#print axioms controls
end L18Link19.Delivery
end
