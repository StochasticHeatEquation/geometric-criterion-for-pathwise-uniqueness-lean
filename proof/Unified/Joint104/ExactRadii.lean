import Unified.Joint104.AllReduced

namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def LeftSeen (z : I) := ∃ k < 32, ∃ xs, earlyMatrix[k]? = some xs ∧
  ∃ a ∈ xs, leftEntry a = z

def RightSeen (z : I) := ∃ a ∈ reductionData, ∃ j < 247, rightEntry j a = z

def Sharp (seen : I → Prop) (e m : Nat) :=
  (∀ z, seen z → permitted z e m) ∧
    (∃ z, seen z ∧ z.hi-z.lo = (e : Int)) ∧
    (∃ z, seen z ∧ z.hi = (m : Int))

theorem leftSharp : Sharp LeftSeen lagWidth lagMag := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨k,hk,xs,hx,a,ha,rfl⟩
    obtain ⟨ys,hy,valid⟩ := everyReduction k hk
    cases Option.some.inj (hy.symm.trans hx)
    exact valid.1.2.2 a ha
  · have n : 1383 < lag12.length := by rw [lagOk12.1]; decide
    exact ⟨_,⟨12,by decide,lag12,rfl,lag12[1383]'(by rw [lagOk12.1]; decide),List.getElem_mem n,rfl⟩,by decide +kernel⟩
  · have n : 18 < lag0.length := by rw [lagOk0.1]; decide
    exact ⟨_,⟨0,by decide,lag0,rfl,lag0[18]'(by rw [lagOk0.1]; decide),List.getElem_mem n,rfl⟩,by decide +kernel⟩

theorem rightSharp : Sharp RightSeen redWidth redMag := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨a,ha,j,hj,rfl⟩
    exact (reductionReady.2 a ha).2 j hj
  · have n : 16 < reductionData.length := by rw [reductionReady.1]; decide
    exact ⟨_,⟨reductionData[16]'(by rw [reductionReady.1]; decide),List.getElem_mem n,0,by decide,rfl⟩,by decide +kernel⟩
  · have n : 1683 < reductionData.length := by rw [reductionReady.1]; decide
    exact ⟨_,⟨reductionData[1683]'(by rw [reductionReady.1]; decide),List.getElem_mem n,0,by decide,rfl⟩,by decide +kernel⟩

theorem least {seen e m} (h : Sharp seen e m) {f n : Nat}
    (u : ∀ z, seen z → permitted z f n) : e ≤ f ∧ m ≤ n := by
  obtain ⟨x,hx,ex⟩ := h.2.1
  obtain ⟨y,hy,ey⟩ := h.2.2
  have a := (u x hx).2.1
  have b := (u y hy).2.2.2
  omega

theorem exactRadius {e m f n} (l : Sharp LeftSeen e m) (r : Sharp RightSeen f n) :
    redRadius e m f n = redRadius lagWidth lagMag redWidth redMag := by
  have u := least l leftSharp.1
  have v := least r rightSharp.1
  have x := least leftSharp l.1
  have y := least rightSharp r.1
  rw [Nat.le_antisymm u.1 x.1,Nat.le_antisymm u.2 x.2,
    Nat.le_antisymm v.1 y.1,Nat.le_antisymm v.2 y.2]

#print axioms leftSharp
#print axioms rightSharp
#print axioms exactRadius
end Joint104.Literal.Upstream
