import Unified.Laplace30.FixedShort

/-! A production B106 realization on an arbitrary fixed driver and
an actual two-path short bound. The external Realized and Actual
packages need supply no extra restart, order or mean assumption. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ : ℝ}

theorem driver_actual_fixed {Ω : Type u} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    [F.IsComplete Q] [F.IsRightContinuous] (D : ClockRoot.Driver Q F α)
    (B : Strong.Fixed α) (ok : RootAux.Admissible α γ) :
    ∃ K : ℝ≥0 → Terminal, (∀ μ : State, ∃ (X : Paths.Process Ω) (z : Paths.Field Ω),
      SchemePath D B.scheme γ μ X z ∧ ∀ t, Q.map (X t) = K t μ) ∧
      (∀ t, SchemeTerminal.{u} (ofFixed B) γ t (K t)) ∧
      ∀ μ X a, SchemePath D B.scheme γ μ X a → ∀ t, K t μ = Q.map (X t) := by
  choose X z hx _ using all_starts_B106 D (ofFixed B) ok
  let K : ℝ≥0 → Terminal := fun t μ => Q.map (X μ t)
  have h : ∀ μ : State, ∃ (U : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D B.scheme γ μ U a ∧ ∀ t, Q.map (U t) = K t μ :=
    fun μ => ⟨X μ,z μ,hx μ,fun _ => rfl⟩
  have hk := realized_fixed h
  exact ⟨K,h,hk,fun μ Y b hy t => (hk t).map_B106 ok hy⟩

theorem short_ordinary_paths (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ f ∈ S, ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (a b : Paths.Field Ω),
      SchemePath D B.scheme γ (μ+ν) X a → SchemePath D B.scheme γ μ Y b →
      let lo := ∫ ω, payoff f (Y T ω) ∂Q
      let hi := ∫ ω, payoff f (X T ω) ∂Q
      0 ≤ lo-hi ∧
      ((mass ν < (T:ℝ)^(powerIndex α γ + 1/2) →
          ∀ P : Terminal, SchemeTerminal.{u} (ofFixed B) γ T P →
            SmallProduct P L ((T:ℝ)^(powerIndex α γ + 1/2))) →
        lo-hi ≤ lo * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) := by
  obtain ⟨C,hC,H⟩ := short_actual_fixed.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht S L hS hd ε he
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S L hS hd ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro B hξ hR Ω m Q ip F iF jF D f hf μ ν X Y a b hx hy
  obtain ⟨K,realized,hs,law⟩ := driver_actual_fixed D B ⟨ha.1,ha.2,hg.1,hg.2⟩
  have mp : Measurable (payoff f) := (hS f hf).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have my := ((scheme_data hy).adapted T).mono (F.le T) le_rfl
  have e := h B hξ hR Ω Q F D K realized f hf μ ν
  unfold delta value at e
  rw [law _ X a hx T,law _ Y b hy T,integral_map mx.aemeasurable mp.aestronglyMeasurable,
    integral_map my.aemeasurable mp.aestronglyMeasurable] at e
  exact ⟨e.1,fun hprod => e.2 fun hn => hprod hn _ (hs T)⟩

end Unified.Laplace30
