import Unified.DotTakeover.Ancestor.RawPhysicalCoarse30
import Unified.Laplace30.ShortLaplaceProof
import Unified.DotTakeover.OriginalRelativeShort
import Unified.Hit27.HitReader27

/-! Short Laplace for arbitrary physical paths and a transfer of the precise
relative cost of any selected terminal kernel, preserving its scalar error. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local16.Window05 (massPower)
open Unified.Laplace30 hiding State
open Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.AncestorPhysical30
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {α γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {D : ClockRoot.Driver P F α}
    {b : Fixed α}

open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.Laplace30.ShortTransfer
variable {Q : ℝ≥0 → Terminal}

/-- Terminal law on the supplied physical input. -/
theorem realized_terminal (hq : Hit27.Realized D b γ Q) (T : ℝ≥0) :
    SchemeTerminal.{u} (ofFixed b) γ T (Q T) := by
  intro μ
  obtain ⟨X,v,hx,law⟩ := hq μ
  exact ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,D,X,v,hx,(law T).symm⟩

theorem realized_price (ok : RootAux.Admissible α γ) (hq : Hit27.Realized D b γ Q)
    (T : ℝ≥0) {J : Set ℝ} (mJ : MeasurableSet J) {ζ : ℝ} (hζ : 0 < ζ)
    {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}
    (hx : SchemePath D b.scheme γ μ X v) :
    value (Q T) (windowTest J ζ) μ = pathF P X T J ζ := by
  have hp : Measurable (payoff (windowTest J ζ)) := (window_test mJ hζ).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have hmap : Q T μ = P.map (X T) := (realized_terminal hq T).map_B106 ok hx
  rw [value,hmap,integral_map mx.aemeasurable hp.aestronglyMeasurable,payoff_pathF P X T mJ]

/-- Every supplied terminal error is preserved verbatim at the physical pair. -/
theorem raw_of_relative (ok : RootAux.Admissible α γ) (hq : Hit27.Realized D b γ Q)
    {T : ℝ≥0} {J : Set ℝ} (mJ : MeasurableSet J) {ζ : ℝ} (hζ : 0 < ζ)
    {a C e : ℝ} (h : OriginalRelativeShort (Q T) (windowTest J ζ) T a C e)
    {μ ν : State} {X Y : Paths.Process Ω} {v w : Paths.Field Ω}
    (hx : SchemePath D b.scheme γ (μ+ν) X v) (hy : SchemePath D b.scheme γ μ Y w) :
    0 ≤ pathF P Y T J ζ - pathF P X T J ζ ∧
    pathF P Y T J ζ - pathF P X T J ζ ≤
      pathF P Y T J ζ * (C * (T:ℝ)^(-a) * ν.toMeasure.real univ + e) := by
  have z := h μ ν
  rw [delta,realized_price ok hq T mJ hζ hy,realized_price ok hq T mJ hζ hx] at z
  exact z

/-- The exact short upper bound for every physical pair, with its original
time exponent and a common threshold for all measurable J in the box. -/
theorem raw_short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ≥0, 0 < T → ∀ B ζ e : ℝ, 0 < ζ → 0 < e →
    ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
    ∀ b : Fixed α, b.ξ ≤ ξ₀ → Icc (-R) R ⊆ b.A →
    ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : ClockRoot.Driver P F α),
    ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-B) B →
    ∀ (μ ν : State) (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
    SchemePath D b.scheme γ (μ+ν) X v → SchemePath D b.scheme γ μ Y w →
    0 ≤ pathF P Y T J ζ - pathF P X T J ζ ∧
    pathF P Y T J ζ - pathF P X T J ζ ≤
      pathF P Y T J ζ * (C * (T:ℝ)^(-massPower α γ) * ν.toMeasure.real univ + e) := by
  obtain ⟨C,hC,_,phys,_⟩ := short_laplace_joint.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht B ζ e hζ he
  obtain ⟨ξ₀,R,hξ,hR,h⟩ := phys T ht (boxTests (1/ζ) B) (1/ζ)
    (fun _ hf => hf.1) (box_decay _ _) e he
  refine ⟨ξ₀,R,hξ,hR,?_⟩
  intro b hb hD Ω ms P ip F iF jF D J mJ hJ μ ν X Y v w hx hy
  have hw : windowTest J ζ ∈ boxTests (1/ζ) B := by
    refine ⟨window_test mJ hζ,?_⟩
    intro x hx'
    exact indicator_of_notMem (fun z => hx'.not_ge (abs_le.mpr (hJ z))) _
  have z := h (ofFixed b) hb hD Ω P F D _ hw μ ν X Y v w hx hy
  dsimp only at z
  rw [payoff_pathF P Y T mJ,payoff_pathF P X T mJ,power_eq] at z
  exact z

end Unified.AncestorPhysical30
