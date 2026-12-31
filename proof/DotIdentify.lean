import DotTerminal

/-! Full finite-time conclusion for any realized subsequential density
and driver limit. Extraction and filtered realization of such a limit
are separate steps. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {U : ∀ n, Fin m → Paths.Field (Ωn n)} {V : Fin m → Paths.Field Ω}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    [F₀.IsComplete P] [F₀.IsRightContinuous] {γ : ℝ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)}

abbrev RawDensity := ∀ T : ℕ, Lp ℝ 1 (slabs T) × Lp ℝ 2 (slabs T)
abbrev Ambient (m : ℕ) := (Fin m → RawDensity) × ArrayR

theorem ambient_polish (m : ℕ) : PolishSpace (Ambient m) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (slabs n) := by
    rw [slab_clock]; unfold Clock.spaceTime; infer_instance
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 1 (slabs n)) := Lp.SecondCountableTopology
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (slabs n)) := Lp.SecondCountableTopology
  have : PolishSpace RawDensity := by unfold RawDensity; infer_instance
  unfold Ambient
  infer_instance

attribute [local instance] ambient_polish
local instance ambientMeas (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambientBorel (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩

def ambient (x : Observed slabs m) : Ambient m := (fun i => (x.1 i).val,x.2)

theorem ambient_cont : Continuous (ambient (m:=m)) :=
  (continuous_pi fun i => continuous_subtypeVal.comp ((continuous_apply i).comp
    continuous_fst)).prodMk continuous_snd

theorem ambient_injective : Function.Injective (ambient (m:=m)) := by
  intro x y h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (funext fun i => Subtype.ext (congrFun (congrArg Prod.fst h) i)) h₂

/-- Every finite list of component/time pairs is retained jointly with
the entire raw observation, in the original strong norms. -/
def AllSlices (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ∀ n, Ωn n → Observed slabs m)
    (L : Ω → Observed slabs m) (Y : ∀ n, Fin m → Paths.Process (Ωn n))
    (Z : Fin m → Paths.Process Ω) :=
  ∀ (d : ℕ) (j : Fin d → Fin m) (t : Fin d → ℝ≥0), (∀ k, 0 < t k) →
    TendstoInDistribution
      (fun n ω => (ambient (X n ω),fun k => Y n (j k) (t k) ω)) atTop
      (fun ω => (ambient (L ω),fun k => Z (j k) (t k) ω)) Pn P

theorem identify_white (ok : RootAux.Admissible 2 γ)
    {s : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime s b)
    (Bn : ∀ n, WhiteNoise (Pn n) (Fn n)) (B : WhiteNoise P F₀)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] packWhite ∘ whiteSheet (Bn n))
    (rl : (fun ω => (L ω).2) =ᵐ[P] packWhite ∘ whiteSheet B)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (eq : ∀ n i, ClockRoot.WhiteEquation (Bn n) (s n) γ (ν n i) (Y n i) (U n i))
    (law : TendstoInDistribution X atTop L Pn P) :
    ∃ Z : Fin m → Paths.Process Ω, (∀ i, ClockRoot.WhiteEquation B b γ (μ i) (Z i) (V i)) ∧
      AllSlices Pn P X L Y Z := by
  obtain ⟨Z,hZ⟩ := recover_white ok reg Bn B rn rl hn hl init eq law
  refine ⟨Z,hZ,?_⟩
  intro d j t ht
  have sm : Small whiteModulus := fun _ he _ hη => white_small he hη
  exact terminal_block reg sm init
    (fun n i => white_slice ok (s n) (hn n) (rn n) (eq n i))
    (fun i => white_slice ok b hl rl (hZ i)) law ambient ambient_cont j t ht

theorem identify_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {s : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime s b)
    (Bn : ∀ n, Stable.MarkedPRM α (Pn n) (Fn n)) (B : Stable.MarkedPRM α P F₀)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] pack ∘ fullArray (Bn n) .all)
    (rl : (fun ω => (L ω).2) =ᵐ[P] pack ∘ fullArray B .all)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (eq : ∀ n i, ClockRoot.MarkedEquation (Bn n) (s n) γ (ν n i) (Y n i) (U n i))
    (law : TendstoInDistribution X atTop L Pn P) :
    ∃ Z : Fin m → Paths.Process Ω, (∀ i, ClockRoot.MarkedEquation B b γ (μ i) (Z i) (V i)) ∧
      AllSlices Pn P X L Y Z := by
  obtain ⟨Z,hZ⟩ := recover_jump ok reg Bn B rn rl hn hl init eq law
  refine ⟨Z,hZ,?_⟩
  intro d j t ht
  exact terminal_block reg (jump_small α) init
    (fun n i => jump_slice ok (s n) (hn n) (rn n) (eq n i))
    (fun i => jump_slice ok b hl rl (hZ i)) law ambient ambient_cont j t ht

end DotIntegrals.Regularization
end
