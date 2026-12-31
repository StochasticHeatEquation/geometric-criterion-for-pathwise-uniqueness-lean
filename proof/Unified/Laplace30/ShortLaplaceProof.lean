import Unified.Laplace30.ConvergenceClosed
import Unified.Laplace30.GridOrigins

/-! Original short Laplace estimate, uniformly over both starts.
The same leading constant works in the terminal law, physical path
and shifted parabolic coordinate versions. -/
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}



theorem short_laplace_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  r3_short_kernel ha hg (stable_near_actual α γ)

theorem short_laplace_joint (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
    (∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) ∧
    (∀ (T : ℝ≥0), 0 < T →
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
      0 ≤ A-B ∧ A-B ≤ A * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) ∧
    (∀ (T : ℝ≥0), 0 < T →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ a c A d R₁ R₂ : ℝ, 0 < a → 0 < c → 0 < A → 0 < d → 0 ≤ R₁ →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ y : ℝ, |y| ≤ R₁ → ∀ G : Strong.Fixed α, G.ξ = a*B.ξ →
      (∀ x, c*x+y ∈ B.A → x ∈ G.A) →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ z : ℝ, |z| ≤ R₂ → ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
      SchemePath D G.scheme γ (μ+ν) X v → SchemePath D G.scheme γ μ Y w →
      let g := fun x => A * f (d*(x-z))
      let lo := ∫ ω, payoff g (Y T ω) ∂Q
      let hi := ∫ ω, payoff g (X T ω) ∂Q
      0 ≤ lo-hi ∧
      lo-hi ≤ lo * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) := by
  obtain ⟨C,hC,h⟩ := short_laplace_actual.{u} ha hg
  have H : ∀ (T : ℝ≥0), 0 < T →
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
  refine ⟨C,hC,h,H,?_⟩
  intro T ht f L hf hf' a c A d R₁ R₂ ha hc hA hd hR₁ ε he
  let S := {g | ∃ b : ℝ, |b| ≤ R₂ ∧ g = fun x => A * f (d*(x-b))}
  obtain ⟨hS,hdec⟩ := scaled_translate_decay (B := R₂) hf hf' hA hd
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S (A*L) hS hdec ε he
  refine ⟨ξ₀/a,c*R+R₁,by positivity,by positivity,?_⟩
  intro B hξ hB y hy G hG heq Ω m Q ip F iF jF D z hz
  have hξ' : G.ξ ≤ ξ₀ := by
    rw [hG,mul_comm]
    exact (le_div_iff₀ ha).mp hξ
  have hr : Icc (-R) R ⊆ G.A := by
    intro x hx
    apply heq
    apply hB
    apply abs_le.mp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hc.le) hy
  exact h (ofFixed G) hξ' hr Ω Q F D _ ⟨z,hz,rfl⟩

theorem short_laplace_cut (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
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
  obtain ⟨C,hC,_,h,_⟩ := short_laplace_joint.{u} ha hg
  exact ⟨C,hC,h⟩

theorem short_laplace_origins (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ a c A d R₁ R₂ : ℝ, 0 < a → 0 < c → 0 < A → 0 < d → 0 ≤ R₁ →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ y : ℝ, |y| ≤ R₁ → ∀ G : Strong.Fixed α, G.ξ = a*B.ξ →
      (∀ x, c*x+y ∈ B.A → x ∈ G.A) →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ z : ℝ, |z| ≤ R₂ → ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
      SchemePath D G.scheme γ (μ+ν) X v → SchemePath D G.scheme γ μ Y w →
      let g := fun x => A * f (d*(x-z))
      let lo := ∫ ω, payoff g (Y T ω) ∂Q
      let hi := ∫ ω, payoff g (X T ω) ∂Q
      0 ≤ lo-hi ∧
      lo-hi ≤ lo * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,_,_,h⟩ := short_laplace_joint.{u} ha hg
  exact ⟨C,hC,h⟩

theorem short_laplace_common_grid (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (J : ℕ → ℕ) (Δ ℓ : ℕ → ℝ≥0), (∀ i, 0 < Δ i) → (∀ i, 0 < ℓ i) →
    (∀ i, (J i:ℝ≥0) * Δ i ≤ ℓ i) →
    ∀ (q b R dn : ℕ → ℝ), (∀ n, 0 < dn n) →
    ∃ e ξ M : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / dn n) atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n ∧ 0 < M n) ∧
      ∀ B : ℕ → Strong.Fixed α, (∀ᶠ n in atTop, atThreshold (B n) (ξ n) (M n)) →
      ∀ i, ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (κ : ℝ≥0 → Terminal),
      (∀ μ : State, ∃ (X : Paths.Process Ω) (v : Paths.Field Ω),
        SchemePath D (B n).scheme γ μ X v ∧ ∀ t, P.map (X t) = κ t μ) →
      (∀ j : ℕ, 0 < j → j ≤ J i → continuousOnBall (κ ((j:ℝ≥0)*Δ i))
        (q i) (b i) (R i) ((j:ℝ)*(Δ i:ℝ)) (massPower α γ) C (e n)) ∧
      (∀ s u : ℝ≥0, ∀ j : Fin (J i),
        let t := (s+u+2*ℓ i) - (s+u+(j.val:ℝ≥0)*Δ i)
        continuousOnBall (κ t) (q i) (b i) (R i) t (massPower α γ) C (e n)) :=
  r3_common_grid ha hg (stable_near_actual α γ)

end Unified.Laplace30.ShortTransfer
