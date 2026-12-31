import LiteralJoint18

noncomputable section
namespace L18Finite
open CertAmp CertOrdered
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {D : List L29Dual.Band} {base : List L29Rows.IntegerRow}

def forgetLine {d r} (l : L29Dual.LineData D base d r) : LineData D base d r where
  events := l.events
  read := l.read
  neg := by
    intro j hj
    exact l.neg j (by simp at hj ⊢; tauto)

def forgetGroup {n A} (g : L29Dual.GroupData D base n A) : GroupData D base n A where
  drop := g.drop
  flag := g.flag
  payload := fun k i j => forgetLine (g.payload k i j)

def forgetNodes {A ts} (g : L29Dual.Nodes D base A ts) : Nodes D base A ts := by
  induction g with
  | full x => exact .full (forgetGroup x)
  | chord x => exact .chord (forgetGroup x)
  | split _ _ l r => exact .split l r

def forgetEnd {A ts} (e : L29Dual.EndData D base A ts) : EndData D base A ts := by
  cases e with
  | maximum flag x => exact .maximum flag (forgetLine x)
  | other x => exact .other (forgetNodes x)

def forgetContents {b : Branch Token} (e : L29Dual.Contents D base b) :
    Contents D base b := by
  induction b with
  | panel p a => exact forgetEnd e
  | split d l r il ir => exact (il e.1,ir e.2)

/-- The conversion retains the actual table, angle list, interval matrices,
    all 35 indexed base families, parameter trees, events and weight lists. -/
def ofJoint (r : L29Dual.JointRecord) : JointRecord where
  table := r.table
  tablePass := r.tablePass
  angles := r.angles
  bands := r.bands
  boxes := fun i => {
    base := (r.boxes i).base
    specs := (r.boxes i).specs
    localBox := (r.boxes i).localBox
    trees := (r.boxes i).trees
    controls := (r.boxes i).controls
    payload := fun q => forgetContents ((r.boxes i).payload q)
  }

theorem same (r : L29Dual.JointRecord) :
    (ofJoint r).table = r.table ∧ (ofJoint r).angles = r.angles ∧ (ofJoint r).bands = r.bands ∧
    ∀ i, ((ofJoint r).boxes i).base = (r.boxes i).base ∧
      ((ofJoint r).boxes i).trees = (r.boxes i).trees := ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem dual_of_instance (h : Nonempty L29Dual.JointRecord) :
    L29Shape.DualStatement := original_dual (h.map ofJoint)

#print axioms ofJoint
#print axioms same
#print axioms dual_of_instance
end L18Finite
