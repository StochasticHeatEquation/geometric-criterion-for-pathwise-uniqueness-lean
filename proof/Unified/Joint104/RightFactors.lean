import Unified.Joint104.AllLag
import Unified.Joint104.EveryPre
import Unified.Joint104.EveryLate

namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 64000000

def RightOrigin (k j : Nat) (w : I) : Prop :=
  if k < 32 then
    ∃ xs, earlyMatrix[k]? = some xs ∧ LagComputed k xs ∧
      Left xs lagWidth lagMag ∧ Right reductionData redWidth redMag ∧
      (∀ i < 1710, PreWeight i j) ∧
      w = earlyRound (earlyCenter reductionData xs j) (redRadius lagWidth lagMag redWidth redMag) ∧
      ∀ ps, Uses ps (earlyInputs reductionData xs j) →
        w.lo*S ≤ Table.actual ps ∧ Table.actual ps ≤ w.hi*S
  else
    ∃ p d, meshPoints[1710+(k-32)]? = some p ∧ constants[j]? = some d ∧
      let (x,y,z,v) := computeWeight Trans.lnTwo p d
      GoodArgs d x y z ∧ w = v

theorem rightFactor (k j : Nat) (hk : k < 507) (hj : j < 247) :
    ∃ v, ∃ w : I, Block.cols[k]? = some v ∧ (Block.digit v j : Int)-S = w.lo ∧
      permitted w rowWidth rowMagnitude ∧ RightOrigin k j w := by
  by_cases hi : k < 32
  · obtain ⟨xs,hx,g⟩ := everyReduction k hi
    obtain ⟨ys,hy,_,lag⟩ := everyCardinal k hi
    have e := Option.some.inj (hy.symm.trans hx)
    subst ys
    obtain ⟨a,b,v,hv,h⟩ := g
    have y := h j hj
    refine ⟨v,_,hv,y.2,y.1,?_⟩
    rw [RightOrigin,ite_eq_left hi]
    refine ⟨xs,hx,lag,a,b,fun i li => EveryPre i (Nat.zero_le _) li j hj,rfl,?_⟩
    intro ps u
    have r := Table.dot_radius (earlyFits a b hj u)
    have l := congrArg List.length u.1
    simp only [earlyInputs,List.length_map,List.length_zip,b.1,a.1,Nat.min_self] at l
    have t : earlyCenter reductionData xs j = Table.dot ps := by
      unfold earlyCenter Table.dot
      rw [←u.1,List.map_map]
      rfl
    rw [l,←t] at r
    exact earlyOutward r.1 r.2
  · obtain ⟨p,hp,v,hv,d,hd,good⟩ := EveryLate (k-32) (Nat.zero_le _) (by omega) j hj
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt hi)] at hv
    simp only [validRow] at good
    obtain ⟨a,b,c,g,e,f,t,z⟩ := good
    refine ⟨v,_,hv,z,t,?_⟩
    rw [RightOrigin,ite_eq_right hi]
    exact ⟨p,d,hp,hd,⟨a,b,c,g,e,f⟩,rfl⟩

#print axioms rightFactor
end Joint104.Literal.Upstream
