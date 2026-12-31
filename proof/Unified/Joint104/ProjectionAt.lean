import Unified.Joint104.ControlStack
import Unified.Joint104.Transposed
import Unified.Joint104.PositiveSource

namespace Joint104.Literal.ControlPack
open Width

def transformed (v : List (List Nat)) (w : List Int) := v.map (value w)
def firstPass (v : List (List Nat)) (w : List Int) (m : Nat) :=
  v.all (accepts m w)

theorem projection {p v w m} (a : Input p v) (b : firstPass v w m = true) :
    Ready (transformed v w) ∧
    ∀ i < 5, ∀ h < 22,
      readRow (22*i+h) (transformed v w) =
        (List.range 20).map (fun j => quantized (rawColumn (Table.panels[p+i]?.getD []) h j) w) ∧
      Limited m (readRow (22*i+h) (transformed v w)) := by
  have c := List.all_eq_true.mp (show v.all (accepts m w) = true from b)
  obtain ⟨length,words⟩ := extent a
  have accept (x) (hx : x ∈ v) := accepted (words x hx).2 (c x hx)
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (accept y hy).2.1
  intro i hi h hh
  constructor
  · apply List.ext_getElem
    · simp only [readRow,transformed,List.length_map,length,List.length_range]
    · intro j hj hk
      have jv : j < v.length := by simpa only [readRow,transformed,List.length_map] using hj
      simp only [readRow,transformed,List.getElem_map,List.getElem_range]
      rw [((accept _ (List.getElem_mem jv)).2.2 (22*i+h) (by omega)).1,fromRaw a hi hh jv]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact ((accept z hz).2.2 _ (by omega)).2

structure Site where
  parameter : List Int
  derivative : List (List Int)
  coefficients : List (List Int)
  m1 : Nat
  m2 : Nat
  mixed : Nat
  final : Nat

def correction (s : Site) (v : List (List Nat)) :=
  applyRows (transformed v s.parameter) s.derivative

def subtract (s : Site) (v : List (List Nat)) (a : List Nat) :=
  joined a (pad (correction s v))

def columns (s : Site) (v : List (List Nat)) (a : List Nat) :=
  applyRows (subtract s v a) s.coefficients

def pass (s : Site) (v : List (List Nat)) (a : List Nat) :=
  firstPass v s.parameter s.m1 &&
  s.derivative.all (fun w => accepts s.m2 w (transformed v s.parameter)) &&
  validDiff s.mixed a (pad (correction s v)) &&
  s.coefficients.all (fun w => accepts s.final w (subtract s v a))

def localRow (p i h : Nat) (w : List Int) :=
  (List.range 20).map fun j => quantized (rawColumn (Table.panels[p+i]?.getD []) h j) w

def fieldRow (s : Site) (p i h : Nat) (a : List Int) :=
  let c := calculate (localRow p i h s.parameter) s.derivative
  List.zipWith (·-·) a (c ++ List.replicate 8 (0:Int))

theorem siteProduct {p v a s} (input : Input p v) (basis : Ready a) (ok : pass s v a = true) :
    Ready (columns s v a) ∧
    ∀ i < 5, ∀ h < 22,
      let w := localRow p i h s.parameter
      let y := fieldRow s p i h (readRow (22*i+h) a)
      Limited s.m1 w ∧ Limited s.m2 (calculate w s.derivative) ∧ Limited s.mixed y ∧
      Limited s.final (calculate y s.coefficients) ∧
      readRow (22*i+h) (columns s v a) = calculate y s.coefficients := by
  simp only [pass,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ok
  have one := projection input h1
  have two := exactRows one.1 h2
  have three := join_ok basis (padded two.1) h3
  have four := exactRows three.1 h4
  refine ⟨four.1,?_⟩
  intro i hi h hh
  have ha : 22*i+h < 110 := by omega
  have b := one.2 i hi h hh
  have c := two.2 _ ha
  have d := three.2 _ ha
  have e := four.2 _ ha
  have first := b.2
  rw [b.1] at first c

  rw [padRow ha,c.1] at d

  have mixed := d.2
  rw [d.1] at e mixed
  exact ⟨first,c.2,mixed,e.2,e.1⟩

#print axioms siteProduct
end Joint104.Literal.ControlPack
