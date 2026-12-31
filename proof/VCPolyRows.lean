import VCPolyTable
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem polys_table (b : Box) {ps : List Poly} (h : polys b.data = some ps) :
    List.Forall₂ (fun p a => Rep p 20 a) ps (table b) := by
  unfold polys at h
  obtain ⟨u,hu,h⟩ := unbind h
  obtain ⟨v,_,h⟩ := unbind h
  have hw : b.data.length = 90 := guarded hu
  have hs := read_rep b hw (by decide : 0 < 5)
  have hb := read_rep b hw (by decide : 1 < 5)
  have hf := read_rep b hw (by decide : 2 < 5)
  have hj := read_rep b hw (by decide : 3 < 5)
  have hp := read_rep b hw (by decide : 4 < 5)
  obtain ⟨ds,hds,h⟩ := unbind h
  obtain ⟨dj,hdj,h⟩ := unbind h
  obtain ⟨dp,hdp,h⟩ := unbind h
  obtain ⟨df,hdf,h⟩ := unbind h
  have ds' := derivative_rep hs (by decide) hds
  have dj' := derivative_rep hj (by decide) hdj
  have dp' := derivative_rep hp (by decide) hdp
  have df' := derivative_rep hf (by decide) hdf
  obtain ⟨da,hda,h⟩ := unbind h
  obtain ⟨dds,hdds,h⟩ := unbind h
  obtain ⟨db,hdb,h⟩ := unbind h
  obtain ⟨ddj,hddj,h⟩ := unbind h
  obtain ⟨ddp,hddp,h⟩ := unbind h
  obtain ⟨js,hjs,h⟩ := unbind h
  have dds' := derivative_rep ds' (by decide) hdds
  have db' := derivative_rep hb (by decide) hdb
  have ddj' := derivative_rep dj' (by decide) hddj
  have ddp' := derivative_rep dp' (by decide) hddp
  have left : List.Forall₂ PairRep
      [read b.data 0,read b.data 1,read b.data 2,read b.data 3,read b.data 4,ds,df,dj,dp]
      (pairs b) :=
    .cons (pair18 hs) (
    .cons (pair18 hb) (
    .cons (pair18 hf) (
    .cons (pair18 hj) (
    .cons (pair18 hp) (
    .cons (pair19 ds') (
    .cons (pair19 df') (
    .cons (pair19 dj') (
    .cons (pair19 dp') (.nil)))))))))
  have pre : List.Forall₂ Staged [ds,dds,db,read b.data 3,dj,ddj,dp,ddp] (prior b) :=
    .cons ((pair19 ds').base) (
    .cons (stage20 dds') (
    .cons ((pair19 db').base) (
    .cons ((pair18 hj).base) (
    .cons ((pair19 dj').base) (
    .cons (stage20 ddj') (
    .cons ((pair19 dp').base) (
    .cons (stage20 ddp') (.nil))))))))
  have right : List.Forall₂ Staged js ((prior b).map (quotQ 19)) :=
    rows_map pre hjs (fun _ _ _ he hq => he.jump_ok hq)
  exact finish (rows_append (paired left hda) right) h

theorem polys_length (b : Box) {ps : List Poly} (h : polys b.data = some ps) :
    ps.length = 26 := (polys_table b h).length_eq.trans (table_length b)

theorem polys_A19 (b : Box) {ps : List Poly} (h : polys b.data = some ps) (k : Fin 9) :
    Rep (ps[k.val]?.getD []) 20 (Initial9.A19 b k) :=
  rows_at (polys_table b h) (table_A19 b k)

theorem polys_DA19 (b : Box) {ps : List Poly} (h : polys b.data = some ps) (k : Fin 9) :
    Rep (ps[k.val+9]?.getD []) 20 (Initial9.DA19 b k) :=
  rows_at (polys_table b h) (table_DA19 b k)

theorem polys_J19 (b : Box) {ps : List Poly} (h : polys b.data = some ps) (k : Fin 8) :
    Rep (ps[k.val+18]?.getD []) 20 (Initial9.jq b k) :=
  rows_at (polys_table b h) (table_J19 b k)

end Old104Bernstein
