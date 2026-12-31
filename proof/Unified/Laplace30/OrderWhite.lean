import Unified.Laplace30.OrderCell
import VectorCells

/-! Original Gaussian finite system, using L22's vector realization
and its occupation estimates. All calls use the same white noise W. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (SiteEquation sites seed zeroOutside)
open Theory12.DC30 (white_from_vector)
open Theory13.DC30 (white_cell_data)
open Unified.Laplace30.DualOrder.Lattice (Profile cone Evolution)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T : ℝ≥0} {γ ξ : ℝ} {b : Fixed 2}
    {n : ℕ} {X : Profile → ℝ → Ω → Profile} {Y : GridFamily Ω}

abbrev SiteField (Ω : Type*) (n : ℕ) := ℝ≥0 → Ω → sites n → ℝ

def WhiteSystem (W : WhiteNoise P F) (n : ℕ) (ξ γ : ℝ) (T : ℝ≥0)
    (X : Profile → ℝ → Ω → Profile) : Prop :=
  ∀ x ∈ cone (sites n), ∃ (μ : State) (Z J : SiteField Ω n),
    seed n μ = (fun i => x i.val) ∧ SiteEquation W μ T ξ γ Z J ∧
      X x = Theory13.DC30.cells Z

theorem white_system_exists (W : WhiteNoise P F) (hn : 0 < n) (T : ℝ≥0)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X, WhiteSystem W n ξ γ T X := by
  have has (x : Profile) : ∃ X : ℝ → Ω → Profile, x ∈ cone (sites n) →
      ∃ (μ : State) (Z J : SiteField Ω n), seed n μ = (fun i => x i.val) ∧
        SiteEquation W μ T ξ γ Z J ∧ X = Theory13.DC30.cells Z := by
    by_cases hx : x ∈ cone (sites n)
    · obtain ⟨μ,Z,J,hz,hs,_⟩ := white_from_vector W hn hξ hg hg'
        (x:=fun i => x i.val) (fun i => hx i.val i.property)
      exact ⟨_,fun _ => ⟨μ,Z,J,hz,hs T T.coe_nonneg,rfl⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose X hX using has
  exact ⟨X,hX⟩

def WhiteDynkin (W : WhiteNoise P F) (n : ℕ) (ξ γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (μ : State) (Z J : SiteField Ω n), SiteEquation W μ T ξ γ Z J →
    ∀ w ∈ cone (sites n), ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    (∫ t in Ioc a b, ∫ ω, Theory13.action (sites n) (1/n) 2 (fun _ => 1)
      (Theory13.exponent ξ γ 2) (Theory13.DC30.cells Z t ω) w ∂P) =
      (∫ ω, Theory13.laplace (sites n) (1/n) (Theory13.DC30.cells Z b ω) w ∂P) -
        ∫ ω, Theory13.laplace (sites n) (1/n) (Theory13.DC30.cells Z a ω) w ∂P

theorem WhiteSystem.evolution (h : WhiteSystem W n ξ γ T X)
    (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (dyn : WhiteDynkin W n ξ γ T) :
    Evolution P (sites n) (1/n) ξ γ 2 (fun _ => 1) T X := by
  constructor
  · intro x hx
    obtain ⟨μ,Z,J,_,hs,he⟩ := h x hx
    rw [he]
    exact (white_cell_data hn (NNReal.coe_pos.mpr ht) hξ hg hg' hs).1
  · intro x hx
    obtain ⟨μ,Z,J,hz,hs,he⟩ := h x hx
    rw [he]
    filter_upwards [(white_cell_data hn (NNReal.coe_pos.mpr ht) hξ hg hg' hs).2.2] with ω hw
    rw [hw,hz]
    funext i
    by_cases hi : i ∈ sites n <;> simp [zeroOutside,Theory13.ext0,hi]
  · intro x hx
    obtain ⟨μ,Z,J,_,hs,he⟩ := h x hx
    rw [he]
    exact (white_cell_data hn (NNReal.coe_pos.mpr ht) hξ hg hg' hs).2.1.forward _ _ _ _
  · intro x hx
    obtain ⟨μ,Z,J,_,hs,he⟩ := h x hx
    rw [he]
    exact dyn μ Z J hs

/-- No lattice-pass limit premise in this finite-dimensional assertion. -/
theorem WhiteSystem.duality (h : WhiteSystem W n ξ γ T X)
    (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (a : Admissible 2 γ)
    (dyn : WhiteDynkin W n ξ γ T) (f : SHEUnified.R3.Start (sites n))
    (dual : ∀ k : ℕ, Lattice.DualDynkin
      (Lattice.model (represents_kappa hξ a.lower a.upper a.power a.sub)
        (by positivity : 0 < (1:ℝ)/n) a.lower (fun _ => 1)
        (D:=sites n) (fun _ _ => Or.inr rfl) k) T f) :
    Lattice.Conditions (sites n) (Lattice.forward P (sites n) (1/n) T X f.val) :=
  Lattice.lattice_dual_of_dynamics (by positivity) hξ a.lower a.upper
    a.power a.sub ht _ (fun _ _ => Or.inr rfl) f
    (h.evolution hn ht hξ ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le dyn) dual

def WhiteGrids (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (T : ℝ≥0)
    (Y : GridFamily Ω) : Prop := ∀ k, WhiteSystem W (k+2) b.ξ γ T (Y k)

theorem white_grids_exist (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (a : Admissible 2 γ)
    (T : ℝ≥0) : ∃ Y, WhiteGrids W b γ T Y := by
  choose Y hY using fun k : ℕ => white_system_exists W (Nat.succ_pos (k+1)) T b.pos
    ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le
  exact ⟨Y,hY⟩

theorem WhiteGrids.evolution (h : WhiteGrids W b γ T Y)
    (a : Admissible 2 γ) (ht : 0 < T) (dyn : ∀ k, WhiteDynkin W (k+2) b.ξ γ T) :
    GridEvolution P b γ T Y := by
  intro k
  have e : activity b.A k = fun _ => 1 := by funext i; simp [activity,b.full rfl]
  rw [e]
  exact (h k).evolution (Nat.succ_pos (k+1)) ht b.pos
    ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le (dyn k)

end Unified.Laplace30.DualOrder
