import DotRegularizationLimit
import L28AtTwo.Records

/-! Projection from the production AllSlices readout, with the original
strong field coordinates and the full packed driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.PathSpace.Group08
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEUnified.PairFive.Repair (Stage)
open Unified.Local16.Strong (Fixed)
open Unified.Couple (whiteCode jumpCode WhiteIndex JumpIndex)
open scoped NNReal ENNReal G23.Coefficient.Parameters
namespace DS5.Grid.AtTwoProof
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] ambient_polish
local instance l28AmbientMeas (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance l28AmbientBorel (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
section
variable {m : ℕ} {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)} {Z : Fin m → Paths.Process Ω}

/-- The retained component is arbitrary, including one of several
coincident starts, and the terminal time is any prescribed positive time. -/
theorem slice_joint {I : Type*} [Countable I] (h : AllSlices Pn P X L Y Z)
    (i : Fin m) {t : ℝ≥0} (ht : 0 < t)
    {f : (ℕ → ℝ) → I → ℝ} (hc : Continuous f) :
    TendstoInDistribution (fun n w => (Y n i t w, f (X n w).2)) atTop
      (fun w => (Z i t w, f (L w).2)) Pn P := by
  have law := h 1 (fun _ => i) (fun _ => t) (fun _ => ht)
  let g : Ambient m × (Fin 1 → State) → State × (I → ℝ) :=
    fun p => (p.2 0, f p.1.2)
  have hg : Continuous g :=
    ((continuous_apply (0:Fin 1)).comp continuous_snd).prodMk
      (hc.comp (continuous_snd.comp continuous_fst))
  exact law.continuous_comp hg

def readWhite (a : ℕ → ℝ) := whiteProject (unpack a).1
def readMark (a : ℕ → ℝ) := jumpProject (unpack a)

theorem readWhite_cont : Continuous readWhite :=
  continuous_whiteProject.comp (continuous_fst.comp unpack_cont)

theorem readMark_cont : Continuous readMark := continuous_jumpProject.comp unpack_cont

variable {F : Filtration ℝ≥0 mΩ}

theorem readWhite_ae (W : WhiteNoise P F) :
    ∀ᵐ w ∂P, readWhite (packWhite (whiteSheet W w)) = whiteCode W w := by
  filter_upwards [whiteProject_ae W] with w hw
  rw [readWhite,sheet_unpack]
  exact hw.symm

theorem readMark_ae {j : Stable.Index} (D : Stable.MarkedPRM j P F) :
    ∀ᵐ w ∂P, readMark (pack (fullArray D .all w)) = jumpCode D w := by
  filter_upwards [jumpProject_ae D] with w hw
  rw [readMark,unpack_pack]
  exact hw.symm
end

variable {q H a β K A D γ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
    {X : ∀ n, Paths.Process (Z n).Ω} {v : ∀ n, Paths.Field (Z n).Ω}
    {μ : State} {j : Stable.Index}
    {W : ∀ n, GaussianAt (Z n)} {N : ∀ n, PoissonAt j (Z n)}
variable {Δ : Type*} [mΔ : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΔ} {Y : Paths.Process Δ} {y : Paths.Field Δ}
    {W₀ : WhiteNoise Q F} {N₀ : Stable.MarkedPRM j Q F}

theorem white_allSlices (h :
    letI : ∀ n, MeasurableSpace (Z n).Ω := fun n => (Z n).m
    letI : ∀ n, IsProbabilityMeasure (Z n).P := fun n => (Z n).pr
    AllSlices (m := 1) (fun n => (Z n).P) Q
      (fun n => raw (fun _ => v n) (packWhite ∘ whiteSheet (W n)))
      (raw (fun _ => y) (packWhite ∘ whiteSheet W₀)) (fun n _ => X n) (fun _ => Y)) :
    AtTwo Z X (fun n => letI := (Z n).m; letI := (Z n).pr; whiteCode (W n)) Q Y
      (whiteCode W₀) := by
  letI : ∀ n, MeasurableSpace (Z n).Ω := fun n => (Z n).m
  letI : ∀ n, IsProbabilityMeasure (Z n).P := fun n => (Z n).pr
  unfold AtTwo
  refine (slice_joint h 0 (t := 2) (by norm_num) readWhite_cont).congr ?_ ?_
  · intro n
    filter_upwards [readWhite_ae (W n)] with w hw
    exact Prod.ext rfl hw
  · filter_upwards [readWhite_ae W₀] with w hw
    exact Prod.ext rfl hw

theorem mark_allSlices (h :
    letI : ∀ n, MeasurableSpace (Z n).Ω := fun n => (Z n).m
    letI : ∀ n, IsProbabilityMeasure (Z n).P := fun n => (Z n).pr
    AllSlices (m := 1) (fun n => (Z n).P) Q
      (fun n => raw (fun _ => v n) (pack ∘ fullArray (N n) .all))
      (raw (fun _ => y) (pack ∘ fullArray N₀ .all)) (fun n _ => X n) (fun _ => Y)) :
    AtTwo Z X (fun n => letI := (Z n).m; letI := (Z n).pr; jumpCode (N n)) Q Y
      (jumpCode N₀) := by
  letI : ∀ n, MeasurableSpace (Z n).Ω := fun n => (Z n).m
  letI : ∀ n, IsProbabilityMeasure (Z n).P := fun n => (Z n).pr
  unfold AtTwo
  refine (slice_joint h 0 (t := 2) (by norm_num) readMark_cont).congr ?_ ?_
  · intro n
    filter_upwards [readMark_ae (N n)] with w hw
    exact Prod.ext rfl hw
  · filter_upwards [readMark_ae N₀] with w hw
    exact Prod.ext rfl hw
end DS5.Grid.AtTwoProof
