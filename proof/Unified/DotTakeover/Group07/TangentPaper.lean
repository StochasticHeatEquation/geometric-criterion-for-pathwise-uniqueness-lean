import Unified.DotTakeover.Group07.Tangent

open Set Real
noncomputable section
namespace Unified.Group07

theorem exponential_tangent_paper {h : ℝ} (hh : 0 < h) :
    let L := h^2/(exp h-1-h)
    let b := exp (-h)*(L-1+h)
    let f := fun s : ℝ => L*(1-exp (-s))/s - exp (-s)
    IsGreatest (f '' Ioi 0) b ∧ f h = b := by
  intro L b f
  obtain ⟨maxi,eq⟩ := exponential_tangent_maximum hh
  refine ⟨⟨⟨h,hh,eq⟩,?_⟩,eq⟩
  rintro _ ⟨s,hs,rfl⟩
  exact (maxi s hs).trans_eq eq

end Unified.Group07

#check Unified.Group07.exponential_tangent_paper
#print axioms Unified.Group07.exponential_tangent_paper
