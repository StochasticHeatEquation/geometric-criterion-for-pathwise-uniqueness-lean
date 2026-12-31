import Certificate4
import Unified.Theory01.Fields
open CertBoxes CertBatch CertTree CertStream CertOrdered CertPaper CertDisc CertConversion SHEUnified.R1 Unified.Local19 Unified.Theory06
noncomputable section
namespace Record11
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {S : Theory01.Field → Prop} (w : Theory01.Record S)

abbrev T := Theory01.Event
def tabAddr (r : Fin 55) (k : Fin 22) (j : Fin 13) (l : Fin 19) (i : Fin 20) :
    Theory01.TableIndex := (⟨r.val+1,by omega⟩,k,j,l,i)
def table (all : ∀ t, S (.table t)) : TableArray ℤ :=
  fun r k j l i => w (.table (tabAddr r k j l i)) (all _)
theorem address (r k j l i) :
    Theory01.offset (tabAddr r k j l i) =
      ((((r.val*22+k.val)*20+i.val)*13+j.val)*19+l.val)+1 := by
  simp [Theory01.offset,tabAddr]
def panel : Panels → Theory01.Panel
  | none => 0
  | some r => ⟨r.val+1,by omega⟩
def axis : Axis → Fin 2
  | .x => 0
  | .y => 1

def validBox (i : ℕ) (hi : i < 35) : Theory01.Box :=
  ⟨(box i).id,by interval_cases i <;> decide⟩
def allowedTail : T → Prop
  | .leaf _ | .split _ => False
  | _ => True

-- Ordinals count only parameter leaves. The tail is preserved byte-for-event.
inductive Decode (b : Theory01.Box) (p : Theory01.Panel)
    (ok : Packet → List T → Prop) : ℕ → List T → Branch T → ℕ → Prop
  | leaf (n : ℕ) (h : S (.leaf (b,p,n))) (tail : List T)
      (shape : ∀ a ∈ tail, allowedTail a)
      (pass : ok (w (.leaf (b,p,n)) h) tail) :
      Decode b p ok n (.leaf n :: tail) (.panel (w (.leaf (b,p,n)) h) tail) (n+1)
  | split (d : Axis) {i j k : ℕ} {u v : List T} {l r : Branch T}
      (hl : Decode b p ok i u l j) (hr : Decode b p ok j v r k) :
      Decode b p ok i (.split (axis d) :: (u ++ v)) (.split d l r) k

def source (b : Theory01.Box) (ok : Packet → List T → Prop) (trees : Panels → Branch T) :=
  ∀ p, ∃ (h : S (.stream b (panel p))) (n : ℕ),
    Decode w b (panel p) ok 0 (w (.stream b (panel p)) h) (trees p) n

theorem forward {b p ok n es t k} (h : Decode w b p ok n es t k) : n < k := by
  induction h with
  | leaf => omega
  | split _ _ _ l r => exact lt_trans l r
#check CertPaper.controls
#print axioms table
#print axioms validBox
#print axioms forward
end Record11
