import L18A21Zero
import L18A21Packets

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open Joint104.Literal

def ZeroForm (row : Bernstein.Row) (r : Local.Input) (b : Box) (l : Lanes.Leaf) (T : Net) :=
  (∃ z, Cardinal.uncompressed z = Cardinal.expected b ∧ Control.Origin row r b (Control.direct z) ∧
    Cut.Valid z r b l ∧ Bernstein.chargeAtZero row = some z.extra ∧ T = directNet z r b) ∨
  (∃ z, Cardinal.unpack z = Cardinal.expected b ∧ Control.Origin row r b (Control.compact z) ∧
    Transform.Valid z r b l ∧ Bernstein.chargeAtZero row = some z.extra ∧ T = compactNet z r b)

theorem actual_zero {d : LegacyData} {row : Bernstein.Row} {r : Local.Input} {b : Box}
    {l : Lanes.Leaf} (hit : (Dual.leaves d.box)[0]? = some l)
    (h : Control.ZeroVerified row r b l) :
    0 < b.nx ∧ 0 < b.nb ∧ ∃ T, ZeroForm row r b l T ∧
      check (b.nx-1) (b.nb-1) T (treeFor d none) := by
  rw [head_packet hit]
  rcases h with ⟨z,hw,hs,hv,hc⟩ | ⟨z,hw,hs,hv,hc⟩
  · obtain ⟨hn,hm,ok⟩ := direct_packet hv
    exact ⟨hn,hm,_,Or.inl ⟨z,hw,hs,hv,hc,rfl⟩,ok⟩
  · obtain ⟨hn,hm,ok⟩ := compact_packet hv
    exact ⟨hn,hm,_,Or.inr ⟨z,hw,hs,hv,hc,rfl⟩,ok⟩

abbrev datum (i : Fin 35) := decodedBox streams_direct i

structure Origin (i : Fin 35) where
  b : Box
  r : Local.Input
  row : Bernstein.Row
  s : Control.Data
  l : Lanes.Leaf
  hb : boxes[i.val]? = some b
  hr : Local.inputs[i.val]? = some r
  hm : Bernstein.rows[i.val]? = some row
  hid : b.id = (datum i).box
  good : Bernstein.Good row r b
  src : Control.Source r row b s
  first : (Dual.leaves (datum i).box)[0]? = some l
  hv : Control.ZeroVerified row r b l
  checked : Lanes.Result l
  pos : ∀ p, 0 < p → p ≤ 55 → Control.PositivePanel b r s (Dual.leaves (datum i).box) p ∧
    Control.ScalarPanel b r s (Dual.leaves (datum i).box) p
  stream : Dual.Stream (datum i)

theorem origin_exists (i : Fin 35) : Nonempty (Origin i) := by
  obtain ⟨b,r,m,s,l,hb,hr,hm,id,good,src,first,hz,ht,hp,str⟩ :=
    controls_direct.controls i.val _ (decoded_at streams_direct i)
  exact ⟨⟨b,r,m,s,l,hb,hr,hm,id,good,src,first,hz,ht,hp,str⟩⟩

def origin (i : Fin 35) := Classical.choice (origin_exists i)

def ComesFrom {i : Fin 35} (b : Origin i) (q : Panels) (T : Net) : Prop :=
  match q with
  | none => ZeroForm b.row b.r b.b b.l T
  | some r => FromDots b.b b.r b.s (r.val+1) T

theorem ordered_packets {i : Fin 35} (b : Origin i) (q : Panels) :
    ∃ T, ComesFrom b q T ∧
      check (b.b.nx-1) (b.b.nb-1) T (treeFor (datum i) q) := by
  have hz := actual_zero (d := datum i) b.first b.hv
  cases q with
  | none => exact hz.2.2
  | some r =>
    exact positive_packet (d := datum i) b.hid hz.1 hz.2.1 r
      (b.pos (r.val+1) (by omega) (by omega)).2

theorem paired_record (i : Fin 35) (q : Panels) :
    Nonempty (L29Dual.Contents (bands19 streams_direct) (base (datum i))
      (treeFor (datum i) q)) ∧
    ∃ T, ComesFrom (origin i) q T ∧
      check ((origin i).b.nx-1) ((origin i).b.nb-1) T (treeFor (datum i) q) :=
  ⟨frozen_contents i q, ordered_packets (origin i) q⟩

#print axioms actual_zero
#print axioms origin_exists
#print axioms ordered_packets
#print axioms paired_record
end L18Link19
end
