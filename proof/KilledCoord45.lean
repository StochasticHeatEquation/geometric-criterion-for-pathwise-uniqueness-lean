import KilledSub45

/-! Scalar coordinates of the full-line white convolution. Projection
onto a translated future test gives the heat test on the past and the
exact corresponding coordinate on the shifted future. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory11.Restart43 (move move_atom move_inner move_ae tr transfer strip_eq initial_pair)
variable {l h : ℝ≥0} {x : Space}


def outside45 (l : ℝ≥0) (x : Space) :=
  move (-(l : ℝ)) x - past l (move (-(l : ℝ)) x)

def row45 (T : ℝ≥0) (x : Space) (p : ℝ≥0 × ℝ) := ⟪x,Conv.atom T p.1 p.2⟫

def walsh45 (W : WhiteNoise P F) (T : ℝ≥0) (c v : ScalarField Ω) :=
  (WalshLine.integral W T).vector (Theory10.drive freeHeat T c v) T

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem line_bound45 (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L) :
    Multiplier F univ c L :=
  ⟨pc,hL,hc,fun _ _ _ h => (h trivial).elim⟩

theorem row_future45 (l s h : ℝ≥0) (x : Space) (y : ℝ) :
    row45 (l+h) (outside45 l x) (l+s,y) = row45 h x (s,y) := by
  simp only [row45,outside45,inner_sub_left,past_inner,
    future_start_projection _ _ _ (show l ≤ l+s from le_self_add),inner_zero_right,sub_zero]
  rw [move_inner,move_atom]

omit m in
theorem row_field45 (T : ℝ≥0) (x : Space) (c v : ScalarField Ω) :
    timeWindow 0 T (Group16Stop.coord x (Theory10.drive freeHeat T c v)) =
      integrand45 T c v (row45 T x) := by
  funext s ω y
  by_cases h : s ∈ Ioc 0 T
  · simp [timeWindow,Group16Stop.coord,Theory10.drive,h.1,h.2,freeHeat,integrand45,row45,
      real_inner_smul_right]
  simp [timeWindow,integrand45,h]

omit m in
theorem shift_row45 (l h : ℝ≥0) (x : Space) (c v : ScalarField Ω) :
    Shift.shiftH (fun _ => l) (segment45 l (l+h) c v (row45 (l+h) (outside45 l x))) =
      integrand45 h (later l c) (later l v) (row45 h x) := by
  funext s ω y
  simp [Shift.shiftH,segment45,integrand45,later,row_future45]

theorem walsh_read45 (W : WhiteNoise P F) (x : Space)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) :
    ∃ J, WhiteRead45 W (integrand45 T c v (row45 T x)) J ∧
      ∀ᵐ ω ∂P, ⟪x,walsh45 W T c v ω⟫ = J T ω := by
  have hd := hv.drive_input freeHeat (line_bound45 pc hL hc)
  have hf := hd.coord_mem x
  rw [← row_field45]
  exact ⟨_,⟨hf.pred.timeWindow 0 T,WalshLine.local_window hf,WalshLine.scalar_eq W hf⟩,
    WalshLine.test W hd x⟩

end Unified.DotTakeover.L44
