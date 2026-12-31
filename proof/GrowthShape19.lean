import QZCertificateReturn
import Unified.Gain37.Final
import Unified.Gain37.Receive
import GrowthWeak15

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local16 Unified.Local17.Physical
open SHEUnified.Group12
open Unified.QuantZoom
namespace SHEUnified.DC30.Growth19
universe u v w
variable {α γ ρ τ : ℝ} {K : Law} {F : FM → ℝ} {G : Measure ℝ → ℝ}

/-- The literal universal shape assertion, with the original closed lower
    endpoint and open upper endpoint. -/
def ShapeFamily : Prop :=
  ∀ {a j : ℝ}, 1 < a → a ≤ 2 → 1 ≤ j → j < 3*(a-1)/2 →
    Real.sqrt (3/2)-1/2 ≤ (3-a)/(2*(a-j)) → (3-a)/(2*(a-j)) < 1 →
    L29Shape.ShapeStatement a j

theorem family_of_dual (dual : L29Shape.DualStatement) : ShapeFamily :=
  fun {a j} ha hu hj ht hl hk => L29Shape.certificate_shape dual ha hu hj ht hl hk

/-- Direct R30 quantitative return on precisely this one kernel, exponent
    and pair of functions. No strict window is needed for these inequalities. -/
theorem quantitative (p : PaperWitness.{v} α γ K ρ F G)
    (shape : Real.sqrt (3/2)-1/2 ≤ powerIndex α γ → powerIndex α γ < 1 →
      L29Shape.ShapeStatement α (α*γ)) : Gain37.Quantitative α γ ρ := by
  intro ha hu hj ht
  have hp := zero_lt_one.trans ha
  have q : PaperWitness.{v} α ((α*γ)/α) K ρ F G := by
    rw [mul_div_cancel_left₀ _ hp.ne']
    exact p
  exact quantitative_return_shape_at_witness ha hu hj ht shape q

theorem quantitative_family (family : ShapeFamily)
    (p : PaperWitness.{v} α γ K ρ F G) : Gain37.Quantitative α γ ρ :=
  fun ha hu hj ht => quantitative p (family ha hu hj ht) ha hu hj ht

/-- The actual strict window locates the single pair α,αγ, even at j = 1. -/
theorem specialize (family : ShapeFamily) (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : powerIndex α γ + ρ < 1)
    (hi : Real.sqrt (3/2)-1/2 < powerIndex α γ) :
    L29Shape.ShapeStatement α (α*γ) := by
  have hρ := p.2.2.2.1.1.1
  obtain ⟨jl,ju⟩ := Gain37.quant_range ok hρ hk
  exact family ok.lower ok.upper jl ju hi.le (show powerIndex α γ < 1 by linarith)

/-- Only the strict high branch consumes the original local shape. -/
theorem endpoint (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : powerIndex α γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ)) :
    Gain37.Endpoint.{u} α γ := by
  by_cases low : powerIndex α γ ≤ Real.sqrt (3/2)-1/2
  · exact Gain37.full_small ok p low hk
  exact Gain37.full_callback ok p (quantitative p (fun _ _ => shape (lt_of_not_ge low))) hk

theorem unit (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : growthHeightExponent α γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ)) :
    UnitGain.{u} α γ :=
  endpoint ok p hk shape

theorem unit_family (family : ShapeFamily) (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : growthHeightExponent α γ + ρ < 1) :
    UnitGain.{0} α γ :=
  Gain37.physical_unit_gain ok p hk (quantitative_family family p)

theorem unit_dual (dual : L29Shape.DualStatement) (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : growthHeightExponent α γ + ρ < 1) :
    UnitGain.{0} α γ :=
  unit_family (family_of_dual dual) ok p hk

/-- A reported return from a probability space of any universe identifies
    the exponent of the given witness. Its K,F,G are left unchanged. -/
theorem same_window (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (ret : ManyLog.Return.{w} α γ τ) :
    ρ = τ ∧ (growthHeightExponent α γ + ρ < 1 ↔ powerIndex α γ + τ < 1) := by
  obtain ⟨_,_,_,_,p',_,_,r',_⟩ := Gain37.strict.{w} ok
  have e := (Growth15.exponent_unique (Gain37.paper_return p) r').trans
    (Gain37.same_return p' ret).symm
  exact ⟨e,by rw [e]; rfl⟩

theorem paper_of_return (ok : RootAux.Admissible α γ) (ret : ManyLog.Return.{v} α γ ρ) :
    ∃ (J : Law) (f : FM → ℝ) (g : Measure ℝ → ℝ), PaperWitness.{v} α γ J ρ f g := by
  obtain ⟨J,σ,f,g,p,_⟩ := Gain37.strict.{v} ok
  exact ⟨J,f,g,by rw [Gain37.same_return p ret]; exact p⟩

end SHEUnified.DC30.Growth19
end
