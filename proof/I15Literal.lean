import I15Final
import Unified.DotTakeover.Zoom.InteriorLevels

/- The body depends only on the V8 spectral clauses that are read by L06.
   The physical semigroup and the one-step open-set estimate are from Interior. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.R5B (S levelMetric vague_level_metric_equiv)
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.Zoom
universe v w
open Unified.Local16 Group01.SuccessWeights Finset RectangleScreen
set_option maxHeartbeats 2200000

theorem rectangle_weights_literal {K : Law} {α γ ρ : ℝ} (a : actualLaw.{w} K α γ)
    {H : FM → ℝ} (mh : Measurable H) (zero : H 0 = 0) (nn : ∀ μ, 0 ≤ H μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => H x.val) 1)
    (pos : positiveBoxes H)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b H μ = b^ρ*H μ)
    {G : Measure ℝ → ℝ} (agree : ∀ μ : FM, G μ.toMeasure = H μ)
    (levels : ∀ L : ℝ, ∀ (s : ℕ → S L) (x : S L),
      Unified.Theory06.Vague.realVague (fun n => (s n).val) x.val →
      Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val)))
    {C₀ C : ℝ} (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) b wide μ ≤ C₀*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
        readQ K focus (powerIndex α γ) b (BoxTail.auxiliary l m) μ ≤
          C*b^ρ*(wide μ+BoxTail.auxiliary l m μ)) 
    (ad : RootAux.Admissible α γ) (hρ : 0 < ρ)
    {r β : ℝ} (hr : ρ < r) (hr' : r < 1-powerIndex α γ)
    (ha : 2*(powerIndex α γ+1/2) < β) (hβ : β < 3-2*r)
    {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0) :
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
      ∃ w : Label h → Ω → ℝ, (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        c ≤ (∫ z, ∑ i, w i z ∂P) ∧
        (∀ z e R, √h ≤ R → R ≤ 2 →
          ∑ i ∈ univ.filter (fun i => RectangleScreen.d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          RectangleScreen.zoom h k (x j) V ∈ box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C  := by

  have q := mul_lt_mul_of_pos_left ad.sub (zero_lt_one.trans ad.lower)
  rw [mul_one] at q
  obtain ⟨q,hj,hq⟩ := exists_between q
  have hit := interior_from_spectral_clauses a mh zero nn unit pos eig agree levels hc₀ hc
    main family (1/32) (by constructor <;> norm_num)
  exact rectangle_weights_original.{v,w} a ad hj hq hρ hr hr' ha hβ hμ
    (InteriorAtRatio.to_paper hit (by norm_num))
#print axioms rectangle_weights_literal
end Unified.DotTakeover.Zoom
