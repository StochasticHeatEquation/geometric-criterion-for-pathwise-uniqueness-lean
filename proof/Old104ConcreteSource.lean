import Old104ConcreteInterpolation
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Control
set_option maxRecDepth 2048
set_option maxHeartbeats 300000

theorem guard_true {P : Prop} [Decidable P] {a : Unit}
    (h : (if P then some () else (failure : Option Unit)) = some a) : P := by
  by_contra hn
  simp [hn,failure] at h

/-- Eliminate actual historical Source, preserving all generated source
    operands and their guards from the same original finite inputs. -/
theorem source_fields {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d) :
    ∃ ps, Joint104.Bernstein.polys row.weights = some ps ∧
      d.p = coefficientGrid ps ∧ d.h = derivativeGrid ps ∧
      d.maps = (Upstream.boxMatrices r (Cardinal.nodes b.nx) (Cardinal.nodes b.nb)).map Prod.snd ∧
      (Upstream.boxMatrices r (Cardinal.nodes b.nx) (Cardinal.nodes b.nb)).all Prod.fst = true ∧
      d.weights = (interpolation r (Cardinal.nodes b.nx) (Cardinal.nodes b.nb)
        (Cardinal.nodes 13) (Cardinal.nodes 19)).2 ∧
      (interpolation r (Cardinal.nodes b.nx) (Cardinal.nodes b.nb)
        (Cardinal.nodes 13) (Cardinal.nodes 19)).1 = true ∧
      Upstream.boxDomain r := by
  unfold Source derive at hs
  obtain ⟨⟨ws,p,h,mats⟩,hop,e⟩ := Option.map_eq_some_iff.mp hs
  subst d
  unfold operands at hop
  simp only [guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hop
  obtain ⟨_,hd,ps,hps,_,hLen,_,hCols,_,hMat,_,hInt,hEq⟩ := hop
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hEq
  exact ⟨ps,hps,rfl,rfl,rfl,guard_true hMat,rfl,guard_true hInt,guard_true hd⟩

#print axioms source_fields
end Old104Adapter