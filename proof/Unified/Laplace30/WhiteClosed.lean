import Unified.Laplace30.ReadSupply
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


omit [F.IsComplete P] [F.IsRightContinuous] in
/-- At the Gaussian endpoint a driver is already part of any terminal-law
realization, even if the laws at distinct starts were constructed separately. -/
theorem white_requirement (ok : RootAux.Admissible α γ)
    (D : ClockRoot.Driver P F α) (V : State → Paths.Process Ω)
    (b : Strong.Fixed α) (ha : α = 2) : ReadRequirement T V D b ok := by
  cases D with
  | white W => trivial
  | @marked δ N => exact (δ.property.2.ne ha).elim

theorem white_one (ok : RootAux.Admissible 2 γ) (b : Strong.Fixed 2)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    DualOrder.OneRealization.{u} ok T b := by
  obtain ⟨Λ,n,Q,iq,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := iq
  let _ := iG
  let _ := jG
  obtain ⟨V,p⟩ := DualOrder.physical_exists D b ok
  exact pass_one ok p (white_requirement ok D V b rfl)

theorem white_product_at (ok : RootAux.Admissible 2 γ) (b : Strong.Fixed 2)
    (ht : 0 < T) (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    ProductAt.{u} γ T b :=
  one_product ok ht (white_one ok b hs)

theorem white_small_product {L M : ℝ} (ok : RootAux.Admissible 2 γ)
    (r : Regularization 2) (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K) :
    SmallProduct K L M :=
  small_of_product ok (white_product_at ok r.asFixed ht hs) hs

theorem white_product_borel (ok : RootAux.Admissible 2 γ)
    (r : Regularization 2) (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  have h : SmallProduct K L (mass ν+1) := white_small_product ok r ht hs
  exact h.extend_test hs ok ht hf μ ν (lt_add_one _)

theorem white_grid (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) : VanishingGrid.{u} 2 γ := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  intro T ht L ε he
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro r _ _ K hs f hf _ _
  refine (Eventually.of_forall ?_).frequently
  intro n μ ν _ _ _ _
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ he.le) (value_nn _ _ _)).trans
    (white_product_borel ok r ht hs hf μ ν)

theorem grid_only_stable (ok : RootAux.Admissible α γ)
    (stable : α < 2 → ActualSupply.{u} ok) : VanishingGrid.{u} α γ := by
  rcases ok.upper.eq_or_lt with he|hl
  · subst α
    exact white_grid ⟨ok.power,ok.sub⟩
  · exact (stable hl).grid ok

theorem short_only_stable (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (stable : α < 2 → ActualSupply.{u} (α:=α) (γ:=γ) ⟨ha.1,ha.2,hg.1,hg.2⟩) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (grid_only_stable _ stable)

end Unified.Laplace30.ShortTransfer
