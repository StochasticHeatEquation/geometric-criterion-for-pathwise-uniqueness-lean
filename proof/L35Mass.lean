import L35Adjust
import L35Peak
import VCPolyPeak
noncomputable section
namespace Old104Geometry
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open CertDisc CertLiteral
variable {b : Box} {ps : List Poly} {r : Hist.Input} {c : Hist.Box}

theorem encoded (h : polys b.data = some ps) : Encoded b ps := by
  constructor
  · intro i hi k _
    unfold field CertStream.B
    by_cases hh : i < 9
    · rw [ite_eq_left hh, dif_pos hh]
      rw [mul_comm]
      exact (div_eq_iff unit_pos.ne').mp
        ((Old104Bernstein.polys_A19 b h ⟨i,hh⟩).real (Initial9.cast_A19 b _) k)
    · rw [ite_eq_right hh,dif_neg hh,dif_pos hi]
      have he := (Old104Bernstein.polys_J19 b h ⟨i-9,by omega⟩).real (Initial9.jq_cast b _) k
      simp only [show (i-9)+18 = i+9 by omega] at he
      rw [mul_comm]
      exact (div_eq_iff unit_pos.ne').mp he
  · intro i hi k _
    rw [deriv,CertStream.d,dif_pos hi,mul_comm]
    exact (div_eq_iff unit_pos.ne').mp
      ((Old104Bernstein.polys_DA19 b h ⟨i,hi⟩).real (Initial9.cast_DA19 b _) k)

theorem recordedMass {row : Row} (w : row.weights = b.data)
    (g : Joint104.Bernstein.Good row r c) : M b = (r.m:ℝ)/r.q := by
  obtain ⟨_,_,_,_,_,_,hv,_,_,ps,h,_,_,peak⟩ := g
  rw [w] at h
  rw [Old104Bernstein.polys_M b h, div_eq_div_iff unit_pos.ne'
      (by exact_mod_cast (Nat.ne_of_gt hv.2.1))]
  rw [mul_comm (r.m:ℝ)]
  exact_mod_cast peak

theorem actualGeometry {i : Fin 35} {row : Row} (p : LocalBox (box i))
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r)
    (w : row.weights = (box i).data) (hg : Joint104.Bernstein.Good row r c) : Geometry p r c :=
  geometry p (fields i hr) hg.2.2.2.2.2.2.1 (recordedMass w hg)

#print axioms encoded
#print axioms recordedMass
#print axioms actualGeometry
end Old104Geometry
end
