import Unified.DotTakeover.ContinuumDC.Canonical
import Unified.DotTakeover.ContinuumDC.ProductUI

/-! Public V8 endpoints. No Borel, integrability, or order hypothesis is
placed on the solution pair beyond the original solution predicates. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : Driver P F a} {b : Fixed a}
    {μ ν : State} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    {v : ℝ≥0}

open ProbabilityTheory
open Local16.Strong (Reader Laws RepresentsFamily WhiteRestart MarkedRestart)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)

/-- The original continuous tests, with the actual measure difference
and the true heat kernel. The two expectations are finite. -/
def Statement (P : Measure Ω) (ν : State) (v : ℝ≥0) (X Y : Ω → State) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∃ B, ∀ z, g z ≤ B) →
  ∀ ψ : State → ℝ, Continuous ψ → (∀ η, 0 ≤ ψ η) → (∃ C, ∀ η, ψ η ≤ C) →
    (∀ ρ η : State, ρ.toMeasure ≤ η.toMeasure → ψ η ≤ ψ ρ) →
    Integrable (fun ω => ψ (Y ω)) P ∧
    Integrable (fun ω => (∫ z, g z ∂((X ω).toMeasure - (Y ω).toMeasure)) * ψ (Y ω)) P ∧
    (∫ ω, (∫ z, g z ∂((X ω).toMeasure - (Y ω).toMeasure)) * ψ (Y ω) ∂P) ≤
      (∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure) * ∫ ω, ψ (Y ω) ∂P

omit [IsProbabilityMeasure P] in
theorem statement_of_pair {A B : Ω → State}
    (ho : ∀ᵐ ω ∂P, (B ω).toMeasure ≤ (A ω).toMeasure)
    (h : ∀ g : ℝ →ᵇ ℝ, (∀ z, 0 ≤ g z) → ∀ ψ : State →ᵇ ℝ,
      (∀ η, 0 ≤ ψ η) → decrease ψ →
      Integrable (fun ω => ψ (B ω)) P ∧
      Integrable (fun ω => increment g (A ω) (B ω) * ψ (B ω)) P ∧
      (∫ ω, increment g (A ω) (B ω) * ψ (B ω) ∂P) ≤
        (∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure) * ∫ ω, ψ (B ω) ∂P) :
    Statement P ν v A B := by
  rintro g cg ng ⟨L,bl⟩ ψ cψ nψ ⟨C,bc⟩ hd
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g cg L (fun x => by
    rw [Real.norm_of_nonneg (ng x)]
    exact bl x)
  let Ψ := BoundedContinuousFunction.ofNormedAddCommGroup ψ cψ C (fun η => by
    rw [Real.norm_of_nonneg (nψ η)]
    exact bc η)
  obtain ⟨hl,hi,hb⟩ := h G ng Ψ nψ hd
  have eq : (fun ω => increment G (A ω) (B ω) * Ψ (B ω)) =ᵐ[P]
      (fun ω => (∫ z, g z ∂((A ω).toMeasure - (B ω).toMeasure)) * ψ (B ω)) :=
    ho.mono fun ω hw => congrArg (fun r => r * ψ (B ω)) (gap_integral hw G).symm
  exact ⟨hl,hi.congr eq,(integral_congr_ae eq).symm.trans_le hb⟩

theorem original_statement
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (v : ℝ≥0) (hv : 0 < v) :
    Statement P ν v (X v) (Y v) :=
  statement_of_pair ((order_pair hx hy).mono fun _ hw => hw v) (continuum_pair hx hy hv)

/-- One jointly measurable canonical strong reader for every deterministic
pair and positive time, using the very same white noise record. -/
theorem white_family (b : Fixed 2) (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f ∧ WhiteRestart.{0} ρ f ∧
      ∀ (μ ν : State) (v : ℝ≥0), 0 < v →
        Statement ρ ν v (atTime f (μ+ν) v) (atTime f μ v) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hr,_⟩ := Local16.Strong.strong_regularization_white.{0} b
    (γ:=γ) ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  refine ⟨ρ,hρ,K,hK,f,hf,hr,fun μ ν v hv => statement_of_pair ?_ ?_⟩
  · exact (hf.ordered μ (μ+ν) (by
      rw [FiniteMeasure.toMeasure_add]
      exact Measure.le_add_right le_rfl)).mono fun _ hw => hw v
  · exact white_reader (b:=b) hf μ ν hv

/-- The same assertion for every stable index and every bounded active
interval on the original full marked array. -/
theorem marked_family (δ : Stable.Index) (b : Fixed δ.val)
    (hg : 1/δ.val ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f ∧ MarkedRestart.{0} δ ρ f ∧
      ∀ (μ ν : State) (v : ℝ≥0), 0 < v →
        Statement ρ ν v (atTime f (μ+ν) v) (atTime f μ v) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hr,_⟩ := Local16.Strong.strong_regularization_marked.{0} δ b
    (γ:=γ) ⟨δ.property.1,δ.property.2.le,hg.1,hg.2⟩
  refine ⟨ρ,hρ,K,hK,f,hf,hr,fun μ ν v hv => statement_of_pair ?_ ?_⟩
  · exact (hf.ordered μ (μ+ν) (by
      rw [FiniteMeasure.toMeasure_add]
      exact Measure.le_add_right le_rfl)).mono fun _ hw => hw v
  · exact marked_reader (δ:=δ) (b:=b) hf μ ν hv

end Unified.Theory12.ContinuumDC
