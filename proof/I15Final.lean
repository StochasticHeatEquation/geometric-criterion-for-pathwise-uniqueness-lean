import I15Rectangle
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Localized
open Unified.Local16 Group01.SuccessWeights Finset RectangleScreen
open Unified.Local17.Physical (powerIndex actualLaw Law full)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v w
set_option maxHeartbeats 2000000
theorem rectangle_weights_original {Q : Law} {α γ q ρ r β : ℝ} (law : actualLaw.{w} Q α γ)
    (ad : RootAux.Admissible α γ) (hj : α*γ < q) (hq : q < α)
    (hρ : 0 < ρ) (hr : ρ < r) (hr' : r < 1-powerIndex α γ)
    (ha : 2*(powerIndex α γ+1/2) < β) (hβ : β < 3-2*r)
    {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0)
    (hit : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε C bL : ℝ, 0 < ε ∧ 0 < C ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, C*b^ρ ≤ sInf ((fun ν =>
        (full Q (powerIndex α γ) b ν).real (inside L ε)) '' Local18.box (2*L))) :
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
          zoom h k (x j) V ∈ box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C  := by
  intro k
  have hk : 0 ≤ k := by
    have a := ad.upper
    have b := ad.lower
    have t := mul_lt_mul_of_pos_left ad.sub (zero_lt_one.trans b)
    unfold k powerIndex
    exact div_nonneg (by linarith) (by linarith)
  have j : 1 ≤ α*γ := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans ad.lower)).mp ad.power
  have interior : Interior (power Q k) ρ := by
    obtain ⟨L₀,h⟩ := hit
    refine ⟨L₀,fun L hl => ?_⟩
    obtain ⟨ε,C,d,he,hc,hd,bound⟩ := h L hl
    refine ⟨ε,C,d,he,hc,hd,fun b hb hu ν hν => ?_⟩
    rw [ret_eq]
    refine (bound b ⟨hb,hu⟩).trans (csInf_le ?_ ⟨ν,(box_iff ν _).mp hν,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨η,_,rfl⟩
    exact measureReal_nonneg
  exact rectangle_from_dependencies ad.lower j hj hq ad.upper hk hρ hr hr' ha hβ hμ
    interior (short_rectangle.{v} ad hj hq)
    (rectangle_scale.{v,w} law ad hj hq (hρ.trans hr)).2
#print axioms rectangle_weights_original
end Unified.DotTakeover.Zoom
