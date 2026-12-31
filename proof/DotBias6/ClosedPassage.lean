import DotBias6.OrdinaryOsc
import DotBias6.Marked
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {θ ζ : Ω → WithTop ℝ≥0} {l K α G : ℝ}

variable [IsProbabilityMeasure P] [F.IsComplete P]

def closedPassage (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ↑(Function.hittingBtwn (fun t => Z t ω) (Ici (exp l)) 0 T)

/-- Every eligible level, with equality at passage included. The tested stopping
time only needs to be bounded by this pathwise first entrance time. -/
theorem uniform_closed_passage
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (ha : 1 < α) (hl : 1 < l) (hlK : l < K-1)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G)
    (hlevel : Eligible (law P Z T) Z T α l) :
    let Q := law P Z T
    let θ := closedPassage Z T l
    ∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
      Integrable (fun ω => log (stoppedValue Z ζ ω)) Q ∧
      (∫ ω, log (stoppedValue Z ζ ω) ∂Q) ≤ G + 1 / (α-1) ∧
      Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
      (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1 := by
  intro Q θ
  have hθ : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0) :=
    fun _ => WithTop.coe_le_coe.mpr (Function.hittingBtwn_le ..)
  have hpre : ∀ᵐ ω ∂Q, ∀ t < (θ ω).untopA, log (Z t ω) < l := by
    filter_upwards [positive hm hn hc h0 T] with ω hw t ht
    obtain ⟨b,hb,hpos⟩ := hw
    change t < Function.hittingBtwn (fun r => Z r ω) (Ici (exp l)) 0 T at ht
    have hle : t ≤ T := ht.le.trans (Function.hittingBtwn_le ..)
    apply (Real.log_lt_iff_lt_exp (hb.trans_le (hpos t hle).1)).mpr
    exact lt_of_not_ge (Function.notMem_of_lt_hittingBtwn
      (f := fun r => Z r ω) (A := Ici (exp l)) (t₀ := 0) (t₁ := T) bot_le ht)
  have h := uniform_stopped_log_entropy hm hn hc h0 ha hl hlK hG hlevel hpre hθ
  intro ζ hs hz
  exact ⟨(h.1 ζ hs hz).1,(h.1 ζ hs hz).2,h.2 ζ hs hz⟩

#check @uniform_closed_passage
#print axioms uniform_closed_passage
end DotBias6
