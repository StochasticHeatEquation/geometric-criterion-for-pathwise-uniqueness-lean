import Unified.Laplace30.Mesh

/-! Keep L11 as a subsequential state-law assertion on actual power
paths. Both the canonical boundary kernel and the mass projection are
deduced. In particular no Laplace estimate is requested of L11. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series (white_power_path marked_power_path)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

universe u v
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ : ℝ} {T : ℝ≥0}

def Vanishing (r : ℕ → Regularization α) : Prop :=
  Tendsto (fun n => (r n).ξ) atTop (𝓝 0) ∧
  ∀ B : Set ℝ, Bornology.IsBounded B → ∀ᶠ n in atTop, B ⊆ (r n).D

def SchemeTerminal (r : Regularization α) (γ : ℝ) (T : ℝ≥0) (P : Terminal) : Prop :=
  ∀ μ : State, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω)
    (_ : IsProbabilityMeasure Q) (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (_ : G.IsComplete Q) (_ : G.IsRightContinuous) (D : ClockRoot.Driver Q G α)
    (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a ∧ P μ = Q.map (X T)

theorem SchemeTerminal.prob {r : Regularization α} {P : Terminal}
    (hs : SchemeTerminal.{u} r γ T P) (μ : State) : IsProbabilityMeasure (P μ) := by
  obtain ⟨Ω,m,Q,ip,G,iG,jG,D,X,a,h,e⟩ := hs μ
  letI := m
  letI := ip
  letI := iG
  letI := jG
  rw [e]
  exact (Measure.isProbabilityMeasure_map_iff
    (((scheme_data h).adapted T).mono (G.le T) le_rfl).aemeasurable).mpr ip

theorem SchemeTerminal.mean {r : Regularization α} {P : Terminal}
    (hs : SchemeTerminal.{u} r γ T P) (ht : 0 < T) : OrdinaryMean P T := by
  intro μ f L hf
  obtain ⟨Ω,m,Q,ip,G,iG,jG,D,X,a,h,e⟩ := hs μ
  letI := m
  letI := ip
  letI := iG
  letI := jG
  rw [e]
  exact ordinary_mean_at Q (scheme_heat h).law ht hf

theorem boundary_of_power_path {Ω : Type v} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 m}
    [G.IsComplete Q] [G.IsRightContinuous] {D : ClockRoot.Driver Q G α}
    {μ : State} {X : Paths.Process Ω} {a : Paths.Field Ω}
    (h : SchemePath D .power γ μ X a) :
    ∃ K : Law, Theory15.BoundaryPower Q G μ X a K α γ := by
  cases D with
  | white W =>
    have hW := white_power_path (W := W) h
    exact ⟨Shift.whiteKernel.{v} hW.admissible,Or.inl ⟨W,hW,rfl,rfl⟩⟩
  | @marked δ N =>
    have hN := marked_power_path (D := N) h
    exact ⟨Shift.jumpKernel.{v} (b := δ) hN.admissible,Or.inr ⟨δ,N,hN,rfl,rfl⟩⟩

/-- This is the one-state, one-time projection of L11 before testing
against any observable. The only limiting equation is Scheme.power. -/
def WeakPower (P : ℕ → Terminal) (α γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (μ : ℕ → State) (ν : State),
    Tendsto μ atTop (𝓝 ν) →
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (_ : G.IsComplete Q) (_ : G.IsRightContinuous) (D : ClockRoot.Driver Q G α)
      (X : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D .power γ ν X a ∧
      ∀ ip : ∀ n μ, IsProbabilityMeasure (P n μ), ∀ iq : IsProbabilityMeasure (Q.map (X T)),
        Tendsto (fun j => asProbability (P (φ (ψ j)) (μ (ψ j))) (ip _ _))
          atTop (𝓝 (asProbability (Q.map (X T)) iq))

theorem WeakPower.mass_limit {P : ℕ → Terminal} (hw : WeakPower.{v} P α γ T)
    (ip : ∀ n μ, IsProbabilityMeasure (P n μ)) : PowerLimit.{v} P α γ T := by
  intro φ hφ μ ν hμ
  obtain ⟨ψ,hψ,Ω,m,Q,iq,G,iG,jG,D,X,a,h,lim⟩ := hw φ hφ μ ν hμ
  letI := m
  letI := iq
  letI := iG
  letI := jG
  obtain ⟨K,hK⟩ := boundary_of_power_path h
  have mx := ((scheme_data h).adapted T).mono (G.le T) le_rfl
  have iq' := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr iq
  refine ⟨ψ,hψ,Ω,m,Q,iq,G,jG,iG,X,a,K,hK,?_,?_⟩
  · simpa using mx
  · intro g
    simpa using weak_to_mass_process (Q := Q) (X T) mx
      (fun j => P (φ (ψ j)) (μ (ψ j))) (fun j => ip _ _) (lim ip iq') g

def Passage11 (α γ : ℝ) : Prop :=
  ∀ (T : ℝ≥0), 0 < T → ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal),
    Vanishing r → (∀ n, SchemeTerminal.{u} (r n) γ T (P n)) → WeakPower.{v} P α γ T

def Passage22 {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : Prop :=
  ∀ (T : ℝ≥0), 0 < T → ∀ (r : Regularization α) (P : Terminal),
    SchemeTerminal.{u} r γ T P → ∃ R, Mesh.WeakPass P R ∧ Mesh.CutoffPass ha hg r T R

theorem actual_compact_loss (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (limit : Passage11.{u,v} α γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal), Vanishing r →
      (∀ n, SchemeTerminal.{u} (r n) γ T (P n)) →
      ∀ K : Set ℝ, IsCompact K → ∀ L ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ μ : State, μ Kᶜ = 0 →
          mass μ ≤ (T:ℝ) ^ (powerIndex α γ + 1/2) → ∀ f, Test f L →
          1 - value (P n) f μ ≤ C * (T:ℝ) ^ (-(powerIndex α γ + 1/2)) * mass μ + ε := by
  obtain ⟨C,hC,hn⟩ := compact_laplace_loss.{v} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht r P hv hs
  have ip := fun n => (hs n).prob
  exact hn T (NNReal.coe_pos.mpr ht) P ip ((limit T ht r P hv hs).mass_limit ip)

theorem actual_short_laplace (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (limit : Passage11.{u,v} α γ) (mesh : Passage22.{u} ha hg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal), Vanishing r →
      (∀ n, SchemeTerminal.{u} (r n) γ T (P n)) →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ S, ∀ μ ν,
        0 ≤ delta (P n) f μ ν ∧ delta (P n) f μ ν ≤ value (P n) f μ *
          (C * (T:ℝ) ^ (-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,hn⟩ := short_laplace.{v} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht r P hv hs S L hS hd
  have ip := fun n => (hs n).prob
  refine hn T (NNReal.coe_pos.mpr ht) P ip ((limit T ht r P hv hs).mass_limit ip)
    (fun n => (hs n).mean ht) S L hS hd ?_
  intro n f hf
  obtain ⟨R,hw,hc⟩ := mesh T ht (r n) (P n) (hs n)
  obtain ⟨_,hm,hdec⟩ := Mesh.actual_order ht (ip n) ((hs n).mean ht) hw hc (hS f hf)
  exact ⟨hdec,hm⟩

end Unified.Laplace30
