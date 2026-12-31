import Unified.Joint104.RightMatrix
import Unified.Joint104.WeightEval

-- Upstream/PreWeight
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

def GoodArgs (d : I × I × I) (x y z : I) :=
  0 < d.1.lo ∧ d.1.lo ≤ d.1.hi ∧ legalExp x ∧ 0 < y.lo ∧ y.lo ≤ y.hi ∧ legalExp z

def PreWeight (k j : Nat) :=
  ∃ p a d, meshPoints[k]? = some p ∧ reductionData[k]? = some a ∧ constants[j]? = some d ∧
    let (x,y,z,v) := computeWeight Trans.lnTwo p d
    GoodArgs d x y z ∧ rightEntry j a = v ∧ permitted v redWidth redMag

def testPre (p : I × I) (d : I × I × I) (a : Nat × Nat) (j : Nat) :=
  let (x,y,z,v) := efficient Trans.lnTwo p d
  let l := (((a.1 >>> (512*j)) % 2^512 : Nat) : Int)-2^230
  let h := l + (((a.2 >>> (512*j)) % 2^512 : Nat) : Int)
  0 < d.1.lo ∧ d.1.lo ≤ d.1.hi ∧ legalEff x ∧ 0 < y.lo ∧ y.lo ≤ y.hi ∧ legalEff z ∧
    (⟨l,h⟩ : I) = v

instance (p d a j) : Decidable (testPre p d a j) := by unfold testPre;dsimp only;infer_instance

def preAt (p : I × I) (ds : List (I × I × I)) (a : Nat × Nat) (j : Nat) :=
  match ds[j]? with
  | none => false
  | some d => decide (testPre p d a j)

theorem preChecked {k j p a d} (hp : meshPoints[k]? = some p)
    (ha : reductionData[k]? = some a) (hd : constants[j]? = some d)
    (hj : j < 247) (ok : testPre p d a j) : PreWeight k j := by
  have r := (reductionReady.2 a (List.mem_of_getElem? ha)).2 j hj
  refine ⟨p,a,d,hp,ha,hd,?_⟩
  simp only [testPre,efficient_eq,legalEff,count_eq,←Block.digit_shift] at ok
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,v⟩ := ok
  change rightEntry j a = (computeWeight Trans.lnTwo p d).2.2.2 at v
  rw [v] at r
  exact ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,v,r⟩

theorem preCertificate {k i u a p js}
    (map : k = i*19+u) (hi : i < 90) (hu : u < 19)
    (e : (mapped i)[u]? = some p) (q : reductionData[k]? = some a)
    (order : List.range 247 = js)
    (h : js.all (preAt p (meshConstants Cardinal.xs13 Cardinal.xs19) a) = true) :
    ∀ j < 247, PreWeight k j := by
  rw [←order] at h
  intro j hj
  have y := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  unfold preAt at y
  split at y
  · contradiction
  · rename_i d hd
    have hp : meshPoints[k]? = some p := by rw [map,meshPosition (by omega) hu,e]
    have hc : constants[j]? = some d := by rw [constants,←Cardinal.valid13.1,←Cardinal.valid19.1,hd]
    exact preChecked hp q hc hj (of_decide_eq_true y)
#print axioms preCertificate
end Joint104.Literal.Upstream
