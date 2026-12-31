import Unified.Laplace30.B106Family

/-! Explicit original quantifier order. A single pair of positive
thresholds works for every regularized equation, every admissible
finite start, every bounded nonnegative Borel test and any ordinary
realization on the original filtered space. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000

theorem compact_laplace_loss_whole {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0), 0 < T → ∀ K : Set ℝ, IsCompact K →
      ∀ L ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ (r : Regularization α), r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α) (μ : FiniteMeasure ℝ),
      μ Kᶜ = 0 → (μ.mass : ℝ) ≤ (T:ℝ) ^ (powerIndex α γ + 1/2) →
      ∀ (X : Paths.Process Ω) (a : Paths.Field Ω), SchemePath D r.scheme γ μ X a →
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
        1 - (∫ ω, Real.exp (-(∫ x, f x ∂(X T ω).toMeasure)) ∂Q) ≤
          C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * (μ.mass : ℝ) + ε := by
  obtain ⟨C,hC,H⟩ := compact_loss_production.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht K hk L ε he
  let p := fun (_ : Regularization α) (P : Terminal) =>
    ∀ μ : State, μ Kᶜ = 0 → mass μ ≤ (T:ℝ) ^ (powerIndex α γ + 1/2) →
      ∀ f, Test f L → 1 - value P f μ ≤ C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass μ + ε
  obtain ⟨n,hn⟩ := uniform_small.{u} (γ := γ) (T := T) p
    (fun r P hv hs => H T ht r P hv hs K hk L ε he)
  refine ⟨cutoff n,(n:ℝ)+1,cutoff_pos n,by positivity,?_⟩
  intro r hξ hD Ω m Q ip F iF jF D μ hμ hsize X a sol f mf nf bf
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hr : SmallAt n r := ⟨hξ,fun x hx => hD ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have hf : Test f L := ⟨mf,nf,bf⟩
  have hp : Measurable (payoff f) := hf.obs_meas.neg.exp
  have hm := ((scheme_data sol).adapted T).mono (F.le T) le_rfl
  have e := hn r hr P hs μ hμ (by rwa [mass_eq]) f hf
  rw [value,law μ X a sol,integral_map hm.aemeasurable hp.aestronglyMeasurable,mass_eq] at e
  exact e

end Unified.Laplace30
