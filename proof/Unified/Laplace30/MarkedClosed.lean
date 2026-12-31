import Unified.Laplace30.WhiteClosed
import Unified.Laplace30.OrderSides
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


variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ}

theorem product_of_tasks (ht : 0 < T)
    (p : DualOrder.Physical (.marked N) b γ U)
    (l : DualOrder.LineTask N b a T U) (c : DualOrder.MeshTask N b a T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) :=
  marked_product_full ht p (DualOrder.rows_of_tasks l c) hs hf μ ν

/-- This formulation uses the driver already provided by the terminal
law. Only the two marked tasks are requested for a common realization. -/
def StableSides (α γ : ℝ) : Prop :=
  ∀ (δ : Stable.Index), δ.val = α →
    ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (N : Stable.MarkedPRM δ P F) (b : Strong.Fixed δ.val)
      (a : RootAux.Admissible δ.val γ) (T : ℝ≥0), 0 < T →
      ∃ U : State → Paths.Process Ω, DualOrder.Physical (.marked N) b γ U ∧
        DualOrder.LineTask N b a T U ∧ DualOrder.MeshTask N b a T

theorem stable_sides_of_separate
    (line : ∀ (δ : Stable.Index), δ.val = α →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
        (N : Stable.MarkedPRM δ P F) (b : Strong.Fixed δ.val)
        (a : RootAux.Admissible δ.val γ) (T : ℝ≥0), 0 < T →
        ∀ U, DualOrder.Physical (.marked N) b γ U → DualOrder.LineTask N b a T U)
    (mesh : ∀ (δ : Stable.Index), δ.val = α →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
        (N : Stable.MarkedPRM δ P F) (b : Strong.Fixed δ.val)
        (a : RootAux.Admissible δ.val γ) (T : ℝ≥0), 0 < T →
        DualOrder.MeshTask N b a T) :
    StableSides.{u} α γ := by
  intro δ he Λ m Q iq G iG jG N B ok T ht
  obtain ⟨V,p⟩ := DualOrder.physical_exists (.marked N) B ok
  exact ⟨V,p,line δ he Λ Q G N B ok T ht V p,mesh δ he Λ Q G N B ok T ht⟩

theorem product_driver (ok : RootAux.Admissible α γ) (D : ClockRoot.Driver P F α)
    (B : Strong.Fixed α) (ht : 0 < T) (s : StableSides.{u} α γ) :
    ProductAt.{u} γ T B := by
  cases D with
  | white W =>
    obtain ⟨V,p⟩ := DualOrder.physical_exists (.white W) B ok
    exact one_product ok ht (pass_one ok p True.intro)
  | @marked δ N =>
    obtain ⟨V,p,l,c⟩ := s δ rfl Ω P F N B ok T ht
    exact one_product ok ht (marked_one p (DualOrder.rows_of_tasks l c))

theorem sides_product (ok : RootAux.Admissible α γ) (s : StableSides.{u} α γ)
    (r : Regularization α) (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  obtain ⟨Λ,n,Q,iq,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := iq
  let _ := iG
  let _ := jG
  have h : SmallProduct K L (mass ν+1) :=
    small_of_product ok (product_driver ok D r.asFixed ht s) hs
  exact h.extend_test hs ok ht hf μ ν (lt_add_one _)

theorem sides_grid (ok : RootAux.Admissible α γ) (s : StableSides.{u} α γ) :
    VanishingGrid.{u} α γ := by
  intro T ht L ε he
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro r _ _ K hs f hf _ _
  refine (Eventually.of_forall ?_).frequently
  intro n μ ν _ _ _ _
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ he.le) (value_nn _ _ _)).trans
    (sides_product ok s r ht hs hf μ ν)

theorem sides_short_kernel (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (s : StableSides.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (sides_grid ⟨ha.1,ha.2,hg.1,hg.2⟩ s)

theorem sides_common_grid (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (s : StableSides.{u} α γ) :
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
  common_grid ha hg (sides_grid ⟨ha.1,ha.2,hg.1,hg.2⟩ s)

end Unified.Laplace30.ShortTransfer
