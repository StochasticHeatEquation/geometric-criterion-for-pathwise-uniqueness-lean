import DotRegularizationLimit

/-! Identification when the limiting law is already given. This applies
to a joint block of any fixed list of terminal times. -/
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
variable {m : ℕ} {a γ : ℝ} {D : Type} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D] [T2Space (ProbabilityMeasure D)]

attribute [local instance] ambient_polish
local instance ambientMeasHere (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambientBorelHere (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
variable {r : ℕ → Family.{u} m} {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {d : ℕ}

abbrev Block (m d : ℕ) := Ambient m × (Fin d → State)

local instance pmState : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

local instance pmBlock (m d : ℕ) : PseudoMetrizableSpace (Block m d) := by
  have : PseudoMetrizableSpace (Ambient m) := by infer_instance
  have : PseudoMetrizableSpace (Fin d → State) := pseudoMetrizableSpace_pi
  exact pseudoMetrizableSpace_prod

def block {Ω : Type*} (v : Fin m → Paths.Field Ω) (A : Ω → ℕ → ℝ)
    (Y : Fin m → Paths.Process Ω) (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ω : Ω) :
    Block m d := (ambient (raw v A ω),fun k => Y (j k) (t k) ω)

theorem limit_law {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → D} {Y : Ω → D} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {π : ProbabilityMeasure D}
    (hπ : TendstoInDistribution X atTop id Pn (π : Measure D))
    (hl : TendstoInDistribution (fun n => X (φ n)) atTop Y (fun n => Pn (φ n)) P) :
    P.map Y = (π : Measure D) := by
  have he := congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique hl.tendsto (hπ.tendsto.comp hφ.tendsto_atTop))
  simpa only [Measure.coe_toProbabilityMeasure,Measure.map_id] using he

theorem every_limit_white (ok : RootAux.Admissible 2 γ)
    {c : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.WhiteEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (π : ProbabilityMeasure (Block m d))
    (hπ : TendstoInDistribution
      (fun n => block (r (ψ n)).v (packWhite ∘ whiteSheet (W (ψ n))) (r (ψ n)).Y j t)
      atTop id (fun n => (r (ψ n)).S.P) (π : Measure (Block m d))) :
    ∃ (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      (∀ i, ClockRoot.WhiteEquation B b γ (μ i) (Z i) (v i)) ∧
      S.P.map (block v (packWhite ∘ whiteSheet B) Z j t) = (π : Measure (Block m d)) := by
  obtain ⟨φ,S,B,v,Z,hφ,hZ,_,htm⟩ :=
    (regularization_limit_white (r:=r) ok reg init W eq).2 ψ hψ
  exact ⟨S,B,v,Z,hZ,limit_law hφ hπ (htm d j t ht)⟩

theorem every_limit_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {c : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, Stable.MarkedPRM α (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.MarkedEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (π : ProbabilityMeasure (Block m d))
    (hπ : TendstoInDistribution
      (fun n => block (r (ψ n)).v (pack ∘ fullArray (W (ψ n)) .all) (r (ψ n)).Y j t)
      atTop id (fun n => (r (ψ n)).S.P) (π : Measure (Block m d))) :
    ∃ (S : G23.JointLaw.Space.{u}) (B : Stable.MarkedPRM α S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      (∀ i, ClockRoot.MarkedEquation B b γ (μ i) (Z i) (v i)) ∧
      S.P.map (block v (pack ∘ fullArray B .all) Z j t) = (π : Measure (Block m d)) := by
  obtain ⟨φ,S,B,v,Z,hφ,hZ,_,htm⟩ :=
    (regularization_limit_jump (r:=r) ok reg init W eq).2 ψ hψ
  exact ⟨S,B,v,Z,hZ,limit_law hφ hπ (htm d j t ht)⟩

end DotIntegrals.Regularization
end
