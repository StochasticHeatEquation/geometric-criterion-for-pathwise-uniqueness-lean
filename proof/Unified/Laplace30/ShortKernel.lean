import Unified.Laplace30.B106Family
import Unified.Laplace30.UniformShort

/-! Uniformity also covers discontinuous interval tests. A B106 kernel
is supplied as P := fun μ => K μ. Its laws can come from different
ordinary realizations for the different μ. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1400000

theorem short_laplace_kernel {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (mesh : Passage22.{u} ha hg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := actual_short_laplace ha hg (passage11_production.{u} ha hg) mesh
  refine ⟨C,hC,?_⟩
  intro T ht S L hf hd ε he
  let p := fun (_ : Regularization α) (P : Terminal) =>
    ∀ f ∈ S, ∀ μ ν : State,
      0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)
  obtain ⟨n,hn⟩ := uniform_small.{u} (γ := γ) (T := T) p
    (fun r P hv hs => h T ht r P hv hs S L hf hd ε he)
  refine ⟨cutoff n,(n:ℝ)+1,cutoff_pos n,by positivity,?_⟩
  intro r hξ hD
  exact hn r ⟨hξ,fun x hx => hD ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

theorem short_laplace_cut {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (mesh : Passage22.{u} ha hg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ f ∈ S, ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (a b : Paths.Field Ω),
      SchemePath D r.scheme γ (μ+ν) X a → SchemePath D r.scheme γ μ Y b →
      let A := ∫ ω, payoff f (Y T ω) ∂Q
      let B := ∫ ω, payoff f (X T ω) ∂Q
      0 ≤ A-B ∧ A-B ≤ A * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := short_laplace_kernel ha hg mesh
  refine ⟨C,hC,?_⟩
  intro T ht S L hf hd ε he
  obtain ⟨ξ₀,R,hξ₀,hR,hh⟩ := h T ht S L hf hd ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro r hξ hD Ω m Q ip F iF jF D f hfs μ ν X Y a b hx hy
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hp : Measurable (payoff f) := (hf f hfs).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have my := ((scheme_data hy).adapted T).mono (F.le T) le_rfl
  have e := hh r hξ hD P hs f hfs μ ν
  unfold delta value at e
  rw [law _ X a hx, law _ Y b hy, integral_map mx.aemeasurable hp.aestronglyMeasurable,
    integral_map my.aemeasurable hp.aestronglyMeasurable] at e
  exact e

end Unified.Laplace30
