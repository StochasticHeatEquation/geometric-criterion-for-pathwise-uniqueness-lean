import Dot03Bridge.Rate

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Tail Unified.Local18.Backward
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ} {q w a b C γ : ℝ}


variable {β : ℝ} {K : ℝ≥0∞}

/-- The deterministic conditional moment estimate. The exceptional set can depend on r. -/
def MomentBound (P : Measure Ω) (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ)
    (q γ : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ r : ℝ≥0, r < 1 →
    P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖H r ω‖ₑ^(q*γ))

theorem from_clock (ha : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω)
    (hi : H 0 =ᵐ[P] fun _ => w) (hw : 0 ≤ w)
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < 1 →
      Function.leftLim (fun s => H s ω) t ≤ H t ω)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] 1) (𝓝 (H 1 ω)))
    (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1) (hk : K ≠ ∞)
    (bound : MomentBound P F H q γ K) (hb : β ∈ Ioo (0:ℝ) 1) :
    MeasurableSet[F 1] (closedEvent H (β*w)) ∧
    P.real (closedEvent H (β*w)) ≤
      2 * Real.exp (-rate β (K.toReal^(1/q)) * w^(1-γ)) := by
  obtain ⟨X,hx,cx,px,eq⟩ := regular_version ha hc
  have bd : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 X ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖X r ω‖ₑ^(q*γ)) := by
    intro r hr
    have e : (fun ω => maximum r 1 X ω ^ q) =ᵐ[P] fun ω => maximum r 1 H ω ^ q :=
      eq.mono fun ω hw => congrArg (fun z : ℝ≥0∞ => z ^ q) (max_congr hw r)
    have ce : P⁻[fun ω => maximum r 1 X ω ^ q | F r] =ᵐ[P]
        P⁻[fun ω => maximum r 1 H ω ^ q | F r] := condLExp_congr_ae e
    filter_upwards [ce,bound r hr,eq] with ω he hd hw
    rw [he,hw]
    exact hd
  have ix : X 0 =ᵐ[P] fun _ => w := by
    filter_upwards [eq,hi] with ω hw he
    exact (hw 0).trans he
  have h : Data F P X q := ⟨hx,cx,px,hq,
    moment_from_origin (F := F) ix hq hg.1 hk (bd 0 zero_lt_one)⟩
  have rg : Regular F P X q w := by
    refine ⟨h,ix,?_,?_⟩
    · filter_upwards [eq,hj] with ω he hjw t ht ht'
      simpa only [he] using (show Function.leftLim (fun s => H s ω) t ≤ H t ω from hjw t ht ht')
    filter_upwards [eq,hl] with ω he hlw
    simpa only [he] using hlw
  have stop : AtEntrance P F X w γ (K.toReal^(1/q)) :=
    fun b _ ht => stopping_from_q h hk hg bd ht (down_le X b)
  have he : closedEvent H (β*w) =ᵐ[P] closedEvent X (β*w) := by
    apply eventuallyEqSet_iff.2
    filter_upwards [eq] with ω he
    simp only [closedEvent,mem_setOf_eq,he]
  refine ⟨Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (rg.closed _) he,?_⟩
  rw [measureReal_def, measure_congr he]
  exact rg.descent stop hg (by positivity) hw hb

end Dot03Bridge
#check Dot03Bridge.from_clock
#print axioms Dot03Bridge.from_clock
