import Unified.Local17.ManyBoundary

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology ENat
noncomputable section
namespace Unified.Local17.Physical


/-- The bijection carries both open endpoints to the corresponding open
endpoints of the physical window. No finiteness of the boundary is needed. -/
theorem focused_boundary_encard {s : ℝ} (hs : 0 < s) (k x : ℝ) {μ : FM}
    (hμ : μ ∈ Shift.regularMeasures) :
    (lateBoundary (focus s k x μ) ∩ Ioo (-1) 1).encard =
      (lateBoundary μ ∩ Ioo (x - Real.sqrt s) (x + Real.sqrt s)).encard := by
  have hp := Real.sqrt_pos.mpr hs
  let e := (Homeomorph.mulRight₀ (Real.sqrt s) hp.ne').trans (Homeomorph.addRight x)
  have hwin : Ioo (-1:ℝ) 1 = e ⁻¹' Ioo (x - Real.sqrt s) (x + Real.sqrt s) := by
    ext y
    change (-1 < y ∧ y < 1) ↔
      (x - Real.sqrt s < y * Real.sqrt s + x ∧ y * Real.sqrt s + x < x + Real.sqrt s)
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨by linarith [mul_lt_mul_of_pos_right hl hp],
        by linarith [mul_lt_mul_of_pos_right hu hp]⟩
    · rintro ⟨hl,hu⟩
      exact ⟨(mul_lt_mul_iff_left₀ hp).mp (by linarith),
        (mul_lt_mul_iff_left₀ hp).mp (by linarith)⟩
  rw [zoom_boundary hs k x hμ,hwin]
  exact Set.encard_preimage_of_bijective e.bijective
    (lateBoundary μ ∩ Ioo (x - Real.sqrt s) (x + Real.sqrt s))

def unitMany (d : ℕ) : Set FM :=
  {ν | (d : ℕ∞) ≤ (lateBoundary ν ∩ Ioo (-1) 1).encard}

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b : ℝ} {F : Filtration ℕ m}

/-- The past event is arbitrary. Neither it nor the transition is restricted
to surviving states. The first level i = 0 uses the original time zero. -/
theorem focused_many_transition
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k)
    (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    (reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures)
    (i : ℕ) (x : ℝ) (d : ℕ) (S : Set Ω) (hS : MeasurableSet[F i] S) :
    p (S ∩ {ω | (d : ℕ∞) ≤
      (terminalBoundary X ω ∩ Ioo (x - Real.sqrt (b^i)) (x + Real.sqrt (b^i))).encard}) =
        ∫⁻ ω in S, K 1 (levels k b X x i ω) (unitMany d) ∂p := by
  refine centered_terminal hb sc ad tr past (many_unit_borel d) i x ?_ hS
  filter_upwards [reg] with ω hω
  change (d : ℕ∞) ≤ (lateBoundary (X 1 ω) ∩
    Ioo (x - Real.sqrt (b^i)) (x + Real.sqrt (b^i))).encard ↔
    (d : ℕ∞) ≤ (lateBoundary (focus (b^i) k x (X 1 ω)) ∩ Ioo (-1) 1).encard
  rw [focused_boundary_encard (pow_pos hb.1 i) k x hω]

/-- Transition input of StrictVisits.conditional_many_lower, for any
deterministic enumeration x, before choosing a center on a past event. -/
theorem actual_focused_many_transition {α γ : ℝ} {μ : FM} {u : Paths.Field Ω}
    (actual : actualLaw.{v} K α γ) (hX : realizedHeat K α μ p G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (past : ∀ i, F i = G (1-b^i).toNNReal) (x : ℕ → ℝ) :
    ∀ (i a j : ℕ) (S : Set Ω), MeasurableSet[F i] S →
      p (S ∩ {ω | ((j+1 : ℕ) : ℕ∞) ≤ (terminalBoundary X ω ∩
        Ioo (x a - Real.sqrt (b^i)) (x a + Real.sqrt (b^i))).encard}) =
        ∫⁻ ω in S, K 1 (levels (powerIndex α γ) b X (x a) i ω) (unitMany (j+1)) ∂p := by
  obtain ⟨f,_,hf⟩ := hX.1.fixed 1 one_pos
  have reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures := hf.mono fun ω hw => ⟨f ω,hw⟩
  exact fun i a j => focused_many_transition hb (actual_scaling actual)
    hX.1.adapted hX.2.2.1 past reg i (x a) (j+1)

end Unified.Local17.Physical

#check Unified.Local17.Physical.focused_boundary_encard
#print axioms Unified.Local17.Physical.focused_boundary_encard
#check Unified.Local17.Physical.unitMany
#print axioms Unified.Local17.Physical.unitMany
#check Unified.Local17.Physical.focused_many_transition
#print axioms Unified.Local17.Physical.focused_many_transition
#check Unified.Local17.Physical.actual_focused_many_transition
#print axioms Unified.Local17.Physical.actual_focused_many_transition
