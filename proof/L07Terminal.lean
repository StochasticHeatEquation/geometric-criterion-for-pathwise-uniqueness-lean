import DotRegularizationLimit
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (path path_meas field_known display)
open SHEClosed.Actual.PathSpace.Group08
open SHEClosed.Actual.Limit (start represent_box)
open SHEClosed.Actual.Tight hiding State
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

attribute [local instance] ambient_polish
local instance ambientMeasL07 (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambientBorelL07 (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
variable {m d : ℕ} {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)} {Z : Fin m → Paths.Process Ω}


theorem AllSlices.at_ratio (h : AllSlices Pn P X L Y Z)
    (i : Fin m) {ρ : ℝ} (hρ : ρ < 1) :
    TendstoInDistribution (fun n => Y n i (1-ρ).toNNReal) atTop
      (Z i (1-ρ).toNNReal) Pn P := by
  have he := h 1 (fun _ => i) (fun _ => (1-ρ).toNNReal)
    (fun _ => Real.toNNReal_pos.mpr (sub_pos.mpr hρ))
  exact he.continuous_comp (show Continuous
    (fun p : Ambient m × (Fin 1 → State) => p.2 0) by fun_prop)

variable {a γ : ℝ} {D : Type} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D] [PolishSpace D]

variable {r : ℕ → Family.{u} m} {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {s : ℕ → Scheme a}


theorem L07_terminal_white (ok : RootAux.Admissible 2 γ)
    {c : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.WhiteEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (i : Fin m) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      StrictMono φ ∧
      (∀ i, ClockRoot.WhiteEquation B b γ (μ i) (Z i) (v i)) ∧
      TendstoInDistribution (fun n => (r (φ n)).Y i (1-ρ).toNNReal) atTop
        (Z i (1-ρ).toNNReal) (fun n => (r (φ n)).S.P) S.P := by
  obtain ⟨φ,S,B,v,Z,hφ,hz,_,ha⟩ :=
    (regularization_limit_white (r:=r) ok reg init W eq).2 id strictMono_id
  exact ⟨φ,S,B,v,Z,hφ,hz,ha.at_ratio i hρ⟩

#print axioms L07_terminal_white
#check @L07_terminal_white
theorem L07_terminal_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {c : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, Stable.MarkedPRM α (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.MarkedEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (i : Fin m) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : Stable.MarkedPRM α S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      StrictMono φ ∧
      (∀ i, ClockRoot.MarkedEquation B b γ (μ i) (Z i) (v i)) ∧
      TendstoInDistribution (fun n => (r (φ n)).Y i (1-ρ).toNNReal) atTop
        (Z i (1-ρ).toNNReal) (fun n => (r (φ n)).S.P) S.P := by
  obtain ⟨φ,S,B,v,Z,hφ,hz,_,ha⟩ :=
    (regularization_limit_jump (r:=r) ok reg init W eq).2 id strictMono_id
  exact ⟨φ,S,B,v,Z,hφ,hz,ha.at_ratio i hρ⟩

#print axioms L07_terminal_jump
#check @L07_terminal_jump
#print axioms AllSlices.at_ratio
end DotIntegrals.Regularization