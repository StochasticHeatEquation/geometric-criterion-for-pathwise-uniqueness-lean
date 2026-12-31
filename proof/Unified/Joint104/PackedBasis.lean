import Unified.Joint104.ControlStack
import Unified.Joint104.PositiveSource

-- Upstream/Basis
namespace Joint104.Literal.ControlPack
open Block Width
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5000000

def basisLeft (i : Nat) := Control.lower (Control.basisPanel i (Cardinal.nodes 22))

def sourceBasis (p : Nat) (a : List Nat) :=
  a.length = 20 ∧ Ready a ∧
  ∀ i < 5, ∀ h < 22, readRow (22*i+h) a = ((basisLeft (p+i))[h]?.getD [])

def gridTest (a : List Nat) (i : Nat) (xs : List (List Int)) :=
  (List.range 22).all (fun h => readRow (22*i+h) a == xs[h]?.getD [])

theorem grid_ok {p a} (e : (a.length == 20 && a.all (small 231)) = true)
    (h : ∀ i < 5, gridTest a i (basisLeft (p+i)) = true) : sourceBasis p a := by
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  refine ⟨e.1,fun v hv => Block.bound (by decide) (e.2 v hv),?_⟩
  intro i hi j hj
  exact eq_of_beq (List.all_eq_true.mp (h i hi) j (List.mem_range.mpr hj))


def unshifted (i h : Nat) (ps : List (List Fixed.I)) :=
  calculate ((basisLeft i)[h]?.getD []) (Control.lower ps)

theorem basisProduct {p a ps m} (z : sourceBasis p a)
    (b : (Control.lower ps).all (fun w => accepts m w a) = true) :
    Ready (applyRows a (Control.lower ps)) ∧
    ∀ i < 5, ∀ h < 22, readRow (22*i+h) (applyRows a (Control.lower ps)) =
      unshifted (p+i) h ps ∧ Limited m (unshifted (p+i) h ps) := by
  have u := exactRows z.2.1 b
  refine ⟨u.1,?_⟩
  intro i hi h hh
  have t := u.2 (22*i+h) (by omega)
  rw [z.2.2 i hi h hh] at t
  exact t
#print axioms basisProduct
end Joint104.Literal.ControlPack
