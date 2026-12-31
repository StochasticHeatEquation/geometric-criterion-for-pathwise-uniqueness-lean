import Unified.Joint104.ControlCircuit
import Unified.Joint104.BasisCharge

namespace Joint104.Literal.ControlPack
open Control Nonzero

def packedEntry (v : List Nat) (j h : Nat) :=
  (Block.digit (v[h]?.getD 0) j : Int) - 2^230

def localEntry (ys : List (List Nat)) (w : List Int) (i j h : Nat) :=
  Width.quantized (ys.map fun y => ((readRow (22*i+h) y)[j]?).getD 0) w

/-- Inputs to a single parameter conversion for one block of 110 amplitudes.
The same data include every local site and all fifteen output fields. -/
structure Products (p : Nat) (d : Control.Data) (raw : List (List Nat))
    (basis : List Nat) (count : Nat) : Prop where
  table : Input p raw
  amplitudes : sourceBasis p basis
  heights : (lower d.p).all (fun w => accepts cap w basis) = true
  sites : ∀ c < count, siteTest d raw basis c = true
  parameter : ∀ w ∈ d.param.low, checked cap (stacked d raw basis count) w = true

theorem fieldWords {p d raw basis count} (h : Products p d raw basis count) :
    FieldWords (stacked d raw basis count) := by
  intro y hy
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
  have q := exactSite h.table h.amplitudes h.heights (h.sites c (List.mem_range.mp hc))
  exact ⟨q.1,q.2.1⟩

def sameGrid (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (count i : Nat) (rows : List (List Nat)) :=
  let zs := converted d raw basis count
  rows.length == count && zs.length == count &&
    (rows.zip zs).all (fun r => crossed i r.2 r.1)

theorem parameterAt {p d raw basis count i rows} (h : Products p d raw basis count)
    (same : sameGrid d raw basis count i rows = true) (hi : i < 5)
    {u : Nat} {v} (loc : rows[u]? = some v) :
    ∃ w, d.param.low[u]? = some w ∧ ∀ j < 15, ∀ k < 22,
      packedEntry v j k = localEntry (stacked d raw basis count) w i j k := by
  simp only [sameGrid,converted,Bool.and_eq_true,beq_iff_eq,List.length_map] at same
  obtain ⟨hu,rfl⟩ := List.getElem?_eq_some_iff.mp loc
  have lo := same.1.1
  have len := same.1.2
  have hw : u < d.param.low.length := by omega
  have hz : u < (rows.zip (converted d raw basis count)).length := by
    rw [List.length_zip,converted,List.length_map]
    omega
  have t := List.all_eq_true.mp same.2 _ (List.getElem_mem hz)
  simp only [converted,List.getElem_zip,List.getElem_map] at t
  refine ⟨_,List.getElem?_eq_getElem hw,?_⟩
  intro j hj k hk
  exact (crossedAt (fieldWords h) (h.parameter _ (List.getElem_mem hw)) t hi hk hj).1

def configCharges (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (count : Nat) (cfg : Config) :=
  cfg.f = parameterCharge d raw basis globalSize count ∧
  cfg.mb = (maximum (converted d raw basis count) : Int)

/-- The upper bound uses the same control word whose value was produced
by the parameter tensor product. -/
theorem controlAt {p d raw basis} {b : Box} {i rows r l cfg}
    (h : Products p d raw basis (b.nx*b.nb))
    (same : sameGrid d raw basis (b.nx*b.nb) i rows = true) (hi : i < 5)
    (charge : configCharges d raw basis (b.nx*b.nb) cfg)
    (verified : Dominates b r l cfg rows)
    {u j k} (hu : u < b.nx*b.nb) (hj : j < 15) (hk : k < 22) :
    configCharges d raw basis (b.nx*b.nb) cfg ∧
    ∃ v w a, rows[u]? = some v ∧ d.param.low[u]? = some w ∧
      (Cardinal.encoded (Cardinal.computed (Cardinal.nodes 22)))[k]? = some a ∧
      (∀ t < 22, packedEntry v j t = localEntry (stacked d raw basis (b.nx*b.nb)) w i j t) ∧
      Cut.dominates (Lanes.atLayer l.layers k) b u j (finish cfg r j (Nonzero.total j v a)) := by
  obtain ⟨v,a,hv,ha,conclusion⟩ := dominates verified hu hk hj
  obtain ⟨w,hw,eqRow⟩ := parameterAt h same hi hv
  exact ⟨charge,v,w,a,hv,hw,ha,eqRow j hj,conclusion⟩

#print axioms parameterAt
#print axioms controlAt
end Joint104.Literal.ControlPack
