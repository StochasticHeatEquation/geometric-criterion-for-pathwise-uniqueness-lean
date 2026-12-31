import DotMass
import Actual.OrderedData
import Unified.Theory15.UniformOrbit
import Unified.Theory02.WhiteTerminal
import Unified.Theory01.JumpTerminal

/-! Read each terminal marginal of a moving regularization block.
The coefficient in the target is explicitly the power coefficient.
No equality in law is assumed for unrelated limit spaces. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.PathSpace.Group08
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization.Spectral

attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] ambient_polish
local instance ambientMeas (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambientBorel (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
local instance statePM : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
universe u
variable {m d : ℕ} {γ : ℝ}

section Original
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {v : Paths.Field Ω} {μ : State}

theorem white_power {W : WhiteNoise P F} (ok : RootAux.Admissible 2 γ)
    (h : ClockRoot.WhiteEquation W .power γ μ X v) (s : ℝ≥0) :
    P.map (X s) = Shift.whiteKernel.{0} ⟨ok.power,ok.sub⟩ s μ := by
  have hw : Gaussian.WeakSolution W γ μ X v :=
    SHEClosed.Actual.Tight.Series.white_power_path
      ⟨⟨ok.power,ok.sub⟩, h.choose, h.choose_spec⟩
  rw [Theory15.white_universe.{0,u} ⟨ok.power,ok.sub⟩]
  exact Shift.white_from_state
    (Theory02.WhiteTerminal.whiteStart hw (SHEClosed.Actual.Regularity.gaussian_paths hw)) s

theorem jump_power {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (ok : RootAux.Admissible α.val γ)
    (h : ClockRoot.MarkedEquation D .power γ μ X v) (s : ℝ≥0) :
    P.map (X s) = Shift.jumpKernel.{0} (b:=α) ⟨ok.power,ok.sub⟩ s μ := by
  have hw : Stable.LocalWeakSolution D γ μ X v :=
    SHEClosed.Actual.Tight.Series.marked_power_path
      ⟨⟨ok.power,ok.sub⟩, h.choose, h.choose_spec⟩
  rw [Theory15.jump_universe.{0,u} (b:=α) ⟨ok.power,ok.sub⟩]
  exact Theory01.JumpTerminal.original hw s

end Original

section Projection
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Project before using uniqueness. A probability-valued map equality
alone does not prove measurability of a representative. -/
theorem projected_further {π : ProbabilityMeasure (Block m d)}
    {A : ∀ n, Ωn n → Block m d} {B : Ω → Block m d} {φ : ℕ → ℕ}
    (hπ : TendstoInDistribution A atTop id Pn (π : Measure (Block m d)))
    (hφ : StrictMono φ)
    (hs : TendstoInDistribution (fun n => A (φ n)) atTop B (fun n => Pn (φ n)) P)
    (k : Fin d) :
    (π : Measure (Block m d)).map (fun a => a.2 k) = P.map (fun ω => (B ω).2 k) := by
  have hr : Continuous (fun a : Block m d => a.2 k) :=
    (continuous_apply k).comp continuous_snd
  have hl := (hπ.continuous_comp hr).tendsto
  have hn := (hs.continuous_comp hr).tendsto
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hn)

/-- Retain both the actual terminal state and its total mass. -/
theorem one_with_mass {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)} {Z : Fin m → Paths.Process Ω}
    (hs : AllSlices Pn P X L Y Z)
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k) (k : Fin d) :
    TendstoInDistribution (fun n ω =>
      (Y n (j k) (t k) ω,(Y n (j k) (t k) ω).mass)) atTop
      (fun ω => (Z (j k) (t k) ω,(Z (j k) (t k) ω).mass)) Pn P := by
  have hr : Continuous (fun a : Block m d × (Fin d → ℝ≥0) => (a.1.2 k,a.2 k)) :=
    ((continuous_apply k).comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_apply k).comp continuous_snd)
  exact (hs.with_mass j t ht).continuous_comp hr

end Projection

variable {r : ℕ → Family.{u} m} {ν : ℕ → Fin m → State} {μ : Fin m → State}

theorem white_marginals (ok : RootAux.Admissible 2 γ)
    {c : ℕ → Scheme 2} (reg : (config ok).Regime c .power)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.WhiteEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (π : ProbabilityMeasure (Block m d))
    (hπ : TendstoInDistribution
      (fun n => block (r (ψ n)).v (packWhite ∘ whiteSheet (W (ψ n))) (r (ψ n)).Y j t)
      atTop id (fun n => (r (ψ n)).S.P) (π : Measure (Block m d))) :
    ∀ k : Fin d, (π : Measure (Block m d)).map (fun a => a.2 k) =
      Shift.whiteKernel.{0} ⟨ok.power,ok.sub⟩ (t k) (μ (j k)) := by
  obtain ⟨φ,S,B,v,Z,hφ,hZ,_,hs⟩ :=
    (regularization_limit_white (r:=r) (ν:=ν) (μ:=μ) ok reg init W eq).2 ψ hψ
  intro k
  exact (projected_further hπ hφ (hs d j t ht) k).trans
    (white_power ok (hZ (j k)) (t k))

theorem jump_marginals {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {c : ℕ → Scheme α.val} (reg : (config ok).Regime c .power)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, Stable.MarkedPRM α (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.MarkedEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i))
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (π : ProbabilityMeasure (Block m d))
    (hπ : TendstoInDistribution
      (fun n => block (r (ψ n)).v (pack ∘ fullArray (W (ψ n)) .all) (r (ψ n)).Y j t)
      atTop id (fun n => (r (ψ n)).S.P) (π : Measure (Block m d))) :
    ∀ k : Fin d, (π : Measure (Block m d)).map (fun a => a.2 k) =
      Shift.jumpKernel.{0} (b:=α) ⟨ok.power,ok.sub⟩ (t k) (μ (j k)) := by
  obtain ⟨φ,S,B,v,Z,hφ,hZ,_,hs⟩ :=
    (regularization_limit_jump (r:=r) (ν:=ν) (μ:=μ) ok reg init W eq).2 ψ hψ
  intro k
  exact (projected_further hπ hφ (hs d j t ht) k).trans
    (jump_power ok (hZ (j k)) (t k))

end DotIntegrals.Regularization.Spectral
end
