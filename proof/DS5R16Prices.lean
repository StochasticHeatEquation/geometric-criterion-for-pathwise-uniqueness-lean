import I15Literal
import L14SpectralLiteral

/-! Apply the literal accepted rectangle theorem to the exact common
    witness. The same rho is used for the window and the return bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped Topology ENNReal NNReal
open Unified.Local16 Group01.SuccessWeights Finset RectangleScreen
open Unified.DotTakeover.Zoom (rectangle_weights_literal)
open SHEUnified.Group12
namespace DS5.RealRows
universe v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 220000

def Earned {Ω : Type v} [m : MeasurableSpace Ω] {h : ℝ}
    (F : Filtration ℝ≥0 m) (P : Measure Ω) (U : Paths.Process Ω) (w : Label h → Ω → ℝ)
    (k β L b c C : ℝ) (N : ℕ) : Prop :=
    (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        c ≤ (∫ z, ∑ i, w i z ∂P) ∧
        (∀ z e R, √h ≤ R → R ≤ 2 →
          ∑ i ∈ univ.filter (fun i => RectangleScreen.d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          RectangleScreen.zoom h k (x j) V ∈ box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C

def Prices (α γ β : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
    let k := powerIndex α γ
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let h := b^N
    ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
      ξ ≤ ξ₀ → Set.Icc (-R) R ⊆ A → SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
      ∃ w : Label h → Ω → ℝ, Earned F P U w k β L b c C N

theorem literal_prices {α γ r ρ β : ℝ} {K : Law} {H : FM → ℝ} {G : Measure ℝ → ℝ}
    (witness : PaperWitness.{w} α γ K ρ H G)
    (ad : RootAux.Admissible α γ)
    (hr : ρ < r) (hr' : r < 1-powerIndex α γ)
    (ha : 2*(powerIndex α γ+1/2) < β) (hβ : β < 3-2*r)
    {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0) :
    Prices.{v} α γ β μ := by
  obtain ⟨a,_,_,h,_,_,agree,levels,widePrice⟩ := witness
  obtain ⟨hρ,mh,hz,nn,unit,pos,eig,_,_,⟨C₀,hc₀,main⟩,_⟩ := h
  obtain ⟨C,hc,family⟩ := widePrice 128 le_rfl
  exact rectangle_weights_literal.{v,0} a mh hz (fun ν => (nn ν).1)
    unit pos eig agree levels hc₀ hc main family ad hρ.1 hr hr' ha hβ hμ

theorem same_exponent {α γ : ℝ} (ad : RootAux.Admissible α γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{w} α γ K ρ H G ∧
      ∀ {r β : ℝ}, ρ < r → r < 1-powerIndex α γ →
        2*(powerIndex α γ+1/2) < β → β < 3-2*r →
        ∀ {μ : FiniteMeasure ℝ}, μ ≠ 0 → Prices.{v} α γ β μ := by
  obtain ⟨K,ρ,H,G,wit⟩ := spectral_full.{w} ⟨ad.lower,ad.upper⟩ ⟨ad.power,ad.sub⟩
  exact ⟨K,ρ,H,G,wit,fun hr hu ha hb _ hμ => literal_prices wit ad hr hu ha hb hμ⟩

#print axioms literal_prices
#print axioms same_exponent
end DS5.RealRows
