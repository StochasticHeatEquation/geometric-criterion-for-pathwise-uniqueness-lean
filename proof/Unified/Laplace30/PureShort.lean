import Unified.Laplace30.RowsExhaustion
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

/-- Only the continuous-product part of the order theorem is needed.
The realizing reference noise may depend on b and the observation time. -/
def ProductAt (γ : ℝ) (T : ℝ≥0) (B : Strong.Fixed α) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (D : ClockRoot.Driver P F α) (U : State → Paths.Process Ω),
    DualOrder.Physical D B γ U ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ L : ℝ, Test f L →
      DualOrder.Multiplies (value (DualOrder.laws P U T) f)

theorem small_of_product {L M : ℝ}
    (ok : RootAux.Admissible α γ) (p : ProductAt.{u} γ T B)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K) : SmallProduct K L M := by
  obtain ⟨Λ,m,Q,iq,G,iG,jG,D,V,h,hp⟩ := p
  let _ := m
  let _ := iq
  let _ := iG
  let _ := jG
  rw [hs.law_eq_actual ok h]
  exact fun f hf cf kf _ _ μ ν _ _ _ _ => hp f cf kf L hf μ ν

def ProductSupply (α γ : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
    ∀ B : Strong.Fixed α, atThreshold B ξ R → ProductAt.{u} γ T B

theorem ProductSupply.grid (ok : RootAux.Admissible α γ) (h : ProductSupply.{u} α γ) :
    VanishingGrid.{u} α γ := by
  intro T ht L δ hd
  obtain ⟨ξ,R,hξ,hR,hp⟩ := h T ht
  refine ⟨ξ,R,hξ,hR,?_⟩
  intro r hb hr K hs f hf cf kf
  obtain ⟨Λ,m,Q,iq,G,iG,jG,D,V,hv,hu⟩ := hp r.asFixed ⟨hb,hr⟩
  let _ := m
  let _ := iq
  let _ := iG
  let _ := jG
  have he : K = DualOrder.laws Q V T :=
    SchemeTerminal.law_eq_actual (B:=r.asFixed) hs ok hv
  rw [he]
  refine (Eventually.of_forall ?_).frequently
  intro n μ ν _ _ _ _
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (value_nn _ _ _)).trans
    (hu f cf kf L hf μ ν)

theorem short_product_kernel (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : ProductSupply.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (h.grid ⟨ha.1,ha.2,hg.1,hg.2⟩)

end Unified.Laplace30.ShortTransfer
