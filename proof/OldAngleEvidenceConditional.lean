import OldAngleNodeActual
import OldAngleGuardRaw

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Classical Theory05 Theory05.Universal
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace AC

theorem cast_sizeAt (m : Nat) (p : Old.Poly) :
    Joint104.Literal.AngularCompletion.sizeAt m p =
      Table.sizeAt m (castPoly p) := rfl

theorem cast_degree (m : Nat) (ps : List Old.Node) :
    Joint104.Literal.AngularCompletion.degree m ps =
      Table.degree m (ps.map castNode) := by
  unfold Joint104.Literal.AngularCompletion.degree Table.degree
  rw [List.map_map]
  rfl

theorem cast_atShift (d : Nat) (s : Int) (p : Old.Poly) :
    Joint104.Literal.AngularCompletion.atShift d s p =
      legacyAtShift d s (castPoly p) := rfl

theorem cast_values (d : Nat) (ps : List Old.Node) (s : Int) :
    Joint104.Literal.AngularCompletion.values d ps s =
      legacyValues d (ps.map castNode) s := by
  unfold Joint104.Literal.AngularCompletion.values legacyValues
  rw [List.map_map]
  rfl

/-- Exact same old aggregate A*, S* on the same mapped old nodes; arbitrary
node list, shifts, degree and least-knot function, no arithmetic recompute. -/
theorem cast_result (x : Joint104.Literal.Angle) (m : Nat)
    (ps : List Old.Node) (f : Nat → Nat) :
    Joint104.Literal.AngularCompletion.result x m ps f ↔
      legacyResult (GuardBridge.Actual.angle x) m (ps.map castNode) f := by
  unfold Joint104.Literal.AngularCompletion.result legacyResult
  rw [cast_degree]
  simp only [cast_values]
  rfl

end AC

namespace Evidence
open GuardBridge
variable {x : Joint104.Angular.Entry} {g : Joint104.Angular.Family}
  {e : Joint104.Literal.Angular.Extent} {f : Nat → Nat}

def fr (h : Actual.Evidence x g e f) : Fragment (Actual.entry x) (Actual.fam g) (Actual.data e) f :=
  Actual.fragment h.allowed h.scalar h.operand

theorem literalCoeff_eq_guard (u : Old.Guard) (e : Old.Extent) :
    literalCoeff u e = Actual.literalCoeff u e := rfl

def ext (h : Actual.Evidence x g e f) :
    Extent (asRaw (Actual.entry x) (Actual.fam g) (fractions (fr h).allowed (fr h).scalar)) x.out.j :=
  asExtent (fr h).allowed (fr h).scalar (fr h).bounds

/-- The original old operand's exact node, for the same integer i, old
guardOf, raw rational key and old extent, maps to the actual semantic node. -/
theorem old_node_eq (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity) (h : Actual.Evidence x g e f) (i : Nat) :
    castNode (Joint104.Literal.AngularCompletion.node
      (Joint104.Literal.Angular.guardOf x g) e i) = legacyNode (ext h) i := by
  rw [node_pair_eq,eval,eval,oldFields_eq upper,oldFields_eq upper,
    point_eq,cell_eq,literalCoeff_eq_guard,Actual.literal_coeff_eq (fr h)]
  rfl

theorem old_domains (upper : AC.UpperSeriesIdentity) (h : Actual.Evidence x g e f) :
    ∀ i ≤ e.count.toNat, ∀ second : Bool,
      0 < (rawDen (asRaw (Actual.entry x) (Actual.fam g)
        (fractions (fr h).allowed (fr h).scalar)).w
        (if second then rawCell i else rawPoint i)).lo := by
  intro i hi second
  obtain ⟨_,_,hd⟩ := h.domains i hi second
  have hweight := guard_w_interval (fractions (fr h).allowed (fr h).scalar)
  change 0 < (rawDen
    (rat (guardOf (Actual.entry x) (Actual.fam g)).w
      (guardOf (Actual.entry x) (Actual.fam g)).q)
    (if second then rawCell i else rawPoint i)).lo
  rw [hweight]
  cases second
  · have hcast := gaussian_eq upper (Joint104.Literal.AngularCompletion.nodeArgument i false)
    rw [point_eq] at hcast
    change 0 < (add one (mul (L29Grid.ri (key (Actual.fam g)).w)
      (lift (Joint104.Literal.AngularCompletion.gaussian
        (Joint104.Literal.AngularCompletion.nodeArgument i false))))).lo at hd
    rw [hcast] at hd
    exact hd
  · have hcast := gaussian_eq upper (Joint104.Literal.AngularCompletion.nodeArgument i true)
    rw [cell_eq] at hcast
    change 0 < (add one (mul (L29Grid.ri (key (Actual.fam g)).w)
      (lift (Joint104.Literal.AngularCompletion.gaussian
        (Joint104.Literal.AngularCompletion.nodeArgument i true))))).lo at hd
    rw [hcast] at hd
    exact hd

/-- All of L60's old evaluated projections and the exact old aggregate now
feed the semantic Witness. The only outstanding source identity is the
single old literal upper-series recurrence, explicitly quarantined. -/
def old_checks (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity) (h : Actual.Evidence x g e f) :
    LegacyRowChecks (x := Actual.angle x.out) (asRaw (Actual.entry x) (Actual.fam g)
      (fractions (fr h).allowed (fr h).scalar)) (ext h) (epsilon (Actual.entry x)) := by
  let c := h.converted
  refine ⟨f,c.admissible.w,c.admissible.l,c.admissible.b,c.admissible.b',c.admissible.eps,
    c.admissible.guard,?_,?_,?_,c.powers_ok,?_,c.scalar⟩
  · exact (h.domains 0 (Nat.zero_le _) false).2.1
  · intro i hi
    exact old_domains upper h i hi false
  · intro i hi
    exact old_domains upper h i hi true
  · obtain ⟨_,_,_,_,ho⟩ := h.operand
    have hh := (AC.cast_result x.out
      (Joint104.Literal.AngularCompletion.radius (Joint104.Literal.Angular.guardOf x g))
      ((List.range (e.count.toNat+1)).map (Joint104.Literal.AngularCompletion.node
        (Joint104.Literal.Angular.guardOf x g) e)) f).mp ho
    rw [List.map_map] at hh
    have heq : castNode ∘ Joint104.Literal.AngularCompletion.node
        (Joint104.Literal.Angular.guardOf x g) e = legacyNode (ext h) := by
      funext i
      exact old_node_eq upper eval h i
    rw [heq] at hh
    have hr : Joint104.Literal.AngularCompletion.radius (Joint104.Literal.Angular.guardOf x g) =
        general_radius x.out.j (L29Grid.param (key (Actual.fam g)) x.out.j) := c.range_eq
    rw [hr] at hh
    exact hh

theorem endpoint (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity) (h : Actual.Evidence x g e f) :
    SHEUnified.Group24.R7Shift.Endpoint
      (key (Actual.fam g)).a (key (Actual.fam g)).B (key (Actual.fam g)).l
      (key (Actual.fam g)).b (key (Actual.fam g)).w (L29Grid.index x.out.j)
      (L29Grid.N (Actual.angle x.out)) (epsilon (Actual.entry x)) :=
  endpoint_of_old_rows (old_checks upper eval h)

end Evidence

#print axioms AC.cast_result
#print axioms Evidence.old_node_eq
#print axioms Evidence.old_domains
#print axioms Evidence.old_checks
#print axioms Evidence.endpoint
end L29Grid.OldAngleSemantic.OldCacheLift
