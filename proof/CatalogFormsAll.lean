import CatalogFormsGeom
import L18A21Dispatch

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

theorem forms_all (q p : ℝ) (s : Spec) (hk : 34 ≤ s.choice)
    (hl : s.choice < 767) (hs : Forms.casesOf s = true) :
    HasRow q p (Forms.lower s.choice) := by
  by_cases h94 : s.choice < 94
  · exact forms_tangent q p s.choice hk h94
  by_cases h142 : s.choice < 142
  · exact forms_geom q p s.choice (by omega) h142
  by_cases h296 : s.choice < 296
  · have h : 256 ≤ s.choice := by
      simp [Forms.casesOf] at hs
      omega
    exact forms_sq123 q p s.choice h h296
  by_cases h380 : s.choice < 380
  · exact forms_sq4 q p s.choice (by omega) h380
  by_cases h550 : s.choice < 550
  · have h : 450 ≤ s.choice := by
      simp [Forms.casesOf] at hs
      omega
    exact forms_sq6 q p s.choice h h550
  by_cases h732 : s.choice < 732
  · have h : 564 ≤ s.choice := by
      simp [Forms.casesOf] at hs
      omega
    exact forms_sign q p s.choice h h732
  · exact forms_rt q p s.choice (by omega)

theorem catalog_forms : FixedClaim Forms.casesOf Forms.lower := by
  intro i c sel hk hl hs
  exact forms_all (bottom i) (top i) (Base.spec c) hk hl hs

#print axioms forms_all
#print axioms catalog_forms
end L18Link19.Direct
end
