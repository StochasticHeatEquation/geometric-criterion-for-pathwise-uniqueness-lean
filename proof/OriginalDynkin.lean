import GeneratorDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

open Unified.Theory12 (sites SiteEquation zeroOutside)
open Unified.Theory12.DC30 (markedModel activeSites active_binary marked_cell_data)
open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {n : ℕ} {ξ γ v : ℝ}

theorem white_dynkin_of_local {W : WhiteNoise P F} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {X J : ℝ≥0 → Ω → sites n → ℝ} (hn : 0 < n) (ht : 0 < v) (hξ : 0 < ξ)
    (hg : 1/(2 : ℝ) ≤ γ) (hg' : γ < 1) (hx : SiteEquation W μ v ξ γ X J)
    {w : State} (hw : ∀ i ∈ sites n, 0 ≤ w i)
    (r : ForwardLocal P F (sites n) (1/n) ξ γ 2 (fun _ => 1) w v (cells X))
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    (∫ t in Ioc a b, ∫ ω, action (sites n) (1/n) 2 (fun _ => 1) (exponent ξ γ 2)
      (cells X t ω) w ∂P) =
    (∫ ω, laplace (sites n) (1/n) (cells X b ω) w ∂P) -
      ∫ ω, laplace (sites n) (1/n) (cells X a ω) w ∂P := by
  obtain ⟨hl,ho,_⟩ := white_cell_data hn ht hξ (by linarith) hg'.le hx
  exact forward_dynkin (by positivity) (by norm_num) le_rfl hξ (by linarith) hg'.le
    (fun _ _ => Or.inr rfl) hw hl (ho.forward _ _ _ _) r h0 hab hb

theorem marked_dynkin_of_local {α : Stable.Index} {N : MarkedPRM α P F} {A : Set ℝ}
    {u : Theory11.State (sites n)} {Z : Ω → Theory11.Path (sites n)}
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hu : 0 ≤ u)
    (hx : Theory11.Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    {w : State} (hw : ∀ i ∈ sites n, 0 ≤ w i)
    (r : ForwardLocal P F (sites n) (1/n) ξ γ (α : ℝ)
      (zeroOutside (sites n) (activeSites n A)) w v (cells (fun t ω => Z ω t)))
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    let X := cells (fun t ω => Z ω t)
    (∫ t in Ioc a b, ∫ ω, action (sites n) (1/n) (α : ℝ)
      (zeroOutside (sites n) (activeSites n A)) (exponent ξ γ (α : ℝ)) (X t ω) w ∂P) =
    (∫ ω, laplace (sites n) (1/n) (X b ω) w ∂P) -
      ∫ ω, laplace (sites n) (1/n) (X a ω) w ∂P := by
  intro X
  obtain ⟨hl,ho,_⟩ := marked_cell_data hu hx v
  have he (i : ℤ) (hi : i ∈ sites n) :
      zeroOutside (sites n) (activeSites n A) i = 0 ∨
      zeroOutside (sites n) (activeSites n A) i = 1 := by
    simpa only [zeroOutside, dite_eq_left hi] using active_binary n A ⟨i,hi⟩
  exact forward_dynkin (by positivity) (le_trans zero_le_one α.property.1.le)
    α.property.2.le hξ hg hg'.le he hw hl (ho.forward _ _ _ _) r h0 hab hb

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.white_dynkin_of_local
#print axioms Unified.Theory13.DC30.white_dynkin_of_local
#check Unified.Theory13.DC30.marked_dynkin_of_local
#print axioms Unified.Theory13.DC30.marked_dynkin_of_local
