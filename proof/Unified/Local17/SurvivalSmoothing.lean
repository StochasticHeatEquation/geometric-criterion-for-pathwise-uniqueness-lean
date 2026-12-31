import Unified.Local17.CommonUpper

/-! Ordered couplings at one scale suffice for the full oscillation bound. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem smoothing_of_gate {K : Law} {k b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
    (heat : ∀ μ, heatRead K b μ) (gate : survivalGate K k b) :
    Smoothing (transition K k b) V (modulus Y cost (1/8)) := by
  intro ε he
  let B := priceH b k
  have hp : 0 < B := by
    have := hb.1
    unfold B priceH
    positivity
  let η := ε/(4*(B+2))
  have ep : 0 < η := by unfold η; positivity
  obtain ⟨C,hc,coup⟩ := gate η ep
  refine ⟨8*(B+1+C),by positivity,?_⟩
  intro f N S mf hn hs dom osc x y
  let L := η*(B+2)*S + 2*(B+1+C)*N
  let g := act (full K k b) (restoreZero 0 f)
  have h (μ ν : FM) (hμν : (ν:Measure ℝ) ≤ (μ:Measure ℝ)) (ne : μ ≠ ν) :
      |g μ - g ν| ≤ L * charge μ ν :=
    ordered_smooth hb heat ep hμν ne (coup μ ν hμν ne) mf hn hs dom osc
  have u := unordered (show 0 ≤ L by unfold L; positivity) h (state x) (state y)
  have eq (i : Option State) : g (state i) = extZero (act (transition K k b) f) i := by
    unfold g
    rw [full_restored hb.1 (heat 0) mf k]
    cases i <;> simp only [state,extZero,restoreZero_zero,restoreZero_val]
  have e : 4*L = ε*S+8*(B+1+C)*N := by
    have a : η*(4*(B+2)) = ε := div_mul_cancel₀ _ (by positivity)
    unfold L
    rw [← a]
    ring
  have hY (i : Option State) : moment (state i) 128 = extZero Y i := by
    cases i <;> simp only [state,extZero,Y,moment_zero]
  rw [eq,eq,e,charge,loadPair,hY,hY] at u
  exact u

end Unified.Local17.Physical

#check Unified.Local17.Physical.smoothing_of_gate
#print axioms Unified.Local17.Physical.smoothing_of_gate
