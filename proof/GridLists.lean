import Clipped
import Bisect
open Unified.Local19 Unified.Theory07.Grid CertOps CertRoot SHEUnified.R1 CertDown CertMatrix
noncomputable section
namespace CertGrid
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

structure Basic (r : Fin 55) (k : Fin 22) (j : Fin 13) (l : Fin 19) where
  inner : Bool
  outer : Bool
  pos : 0 < (scale (endpts globalX j) (endpts globalBeta l)).val.lo
  hs : ∀ p, 0 < (dArg inner (scale (endpts globalX j) (endpts globalBeta l)) (CertMesh.brackets.nodes.S p) pos).val.lo
  ht : ∀ p, 0 < (dArg inner (scale (endpts globalX j) (endpts globalBeta l)) (CertMesh.brackets.nodes.T p) pos).val.lo
  hj : ∀ p, 0 < (den (endpts (positivePanel r) k) (CertMesh.brackets.nodes.J p)).val.lo
  hc : ∀ i, 0 < (factors shiftedPanel (CertMesh.brackets.nodes.p i) CertMesh.brackets.nodes.p i).val.lo ∨
    (factors shiftedPanel (CertMesh.brackets.nodes.p i) CertMesh.brackets.nodes.p i).val.hi < 0

abbrev Inputs := ∀ r k j l, Basic r k j l
abbrev G := Unified.Local19.Grid
def collect {ι : Type} [Fintype ι] (f : ι → G) := (Finset.univ : Finset ι).toList.map f
theorem has {ι : Type} [Fintype ι] (f : ι → G) (i : ι) : f i ∈ collect f :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩
abbrev Params := Fin 13 × Fin 19
variable (b : Inputs)
def checks (r k j l) (w c z f : List G) : Checks CertMesh.brackets r k j l :=
  let t := b r k j l
  ⟨t.inner,t.outer,t.pos,t.hs,t.ht,t.hj,t.hc,w,c,z,f⟩
def raw (r k j l i) (w c z f : List G) :=
  (entry CertMesh.brackets (checks b r k j l w c z f)).raw i

variable (r : Fin 55)
def W (s : Fin 22 × Params × SmallRow) :=
  grid ((raw b r s.1 s.2.1.1 s.2.1.2 0 [] [] [] []).W s.2.2)
def C (s : Fin 22 × Params × Fin shiftedPanel.n × SmallRow) :=
  grid ((raw b r s.1 s.2.1.1 s.2.1.2 0 [] [] [] []).C s.2.2.1 s.2.2.2)
def F (s : Fin 22 × Params × Fin 20 × JointRow) :=
  grid ((raw b r s.1 s.2.1.1 s.2.1.2 s.2.2.1 [] [] [] []).F s.2.2.2)
def L (s : Fin 22 × Params × JointRow) :=
  (raw b r s.1 s.2.1.1 s.2.1.2 0 (collect (W b r)) (collect (C b r)) [] []).left s.2.2

def fixed (k j l) := checks b r k j l
  (collect (W b r)) (collect (C b r)) (collect (L b r)) (collect (F b r))
def result (k j l i) := (entry CertMesh.brackets (fixed b r k j l)).raw i
def test (D : TableArray ℤ) : Prop :=
  ∀ r k j l i, |D r k j l i| < 2^52 ∧
    |(result b r k j l i).z-2^398*D r k j l i|+(result b r k j l i).err < 2^398

theorem pass {D : TableArray ℤ} (h : test b D) : CertDown.Test D := by
  refine ⟨CertMesh.brackets,?_⟩
  intro r k j l i
  refine ⟨fixed b r k j l,?_,?_,?_,?_,(h r k j l i).1,(h r k j l i).2⟩
  · intro p; exact has (W b r) (k,(j,l),p)
  · intro a p; exact has (C b r) (k,(j,l),a,p)
  · intro p; exact has (L b r) (k,(j,l),p)
  · intro p; exact has (F b r) (k,(j,l),i,p)

theorem tested {D : TableArray ℤ} (h : test b D)
    (k : Fin 22) (c : Fin 20 → ℝ) {M x β : ℝ} (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55/10^12*M := CertDown.table (pass b h) r k c hc hx hb
#print axioms pass
#print axioms tested
end CertGrid
