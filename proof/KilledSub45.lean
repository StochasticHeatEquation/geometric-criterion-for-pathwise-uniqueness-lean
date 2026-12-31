import KilledAcross45

/-! Transfer of the entire family of original white free states to
each cut. The earlier section of the terminal test is subtracted
from the same integral, including a terminal time equal to the cut. -/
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

open Unified.Theory11.Restart43 (heat_translate)
variable {l h : ℝ≥0} {φ : ℝ → ℝ} {I' : ℝ≥0 → Ω → ℝ}

theorem restart_white_formula45 (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (ht : l+t ≤ T) (hf : BTest φ)
    (hi : WhiteRead45 (Shift.white W l)
      (integrand45 t (later l c) (later l v) (heatTest t φ)) I') :
    ∀ᵐ ω ∂P, evaluate (Y (l+t)) φ ω = startRead (Y l) (heatTest t φ) ω + I' t ω := by
  obtain ⟨J,hj,he⟩ := no_source_white45 hy pc hL hc hv ht hf
  have prev := free_previous45 hy pc hL hc hv (l := l) le_self_add ht hf hj
  obtain ⟨K,hk,h0⟩ := white_segment45 hj l
  rw [← free_shift45] at hi
  have e : ∀ q ω y, segment45 l (l+t) c v (heatTest (l+t) φ) q ω y =
      if q ∈ Ioc l (l+t) then integrand45 (l+t) c v (heatTest (l+t) φ) q ω y else 0 := by
    intro q ω y
    by_cases hq : q ∈ Ioc l (l+t)
    · have hq' : q ∈ Ioc 0 (l+t) := ⟨lt_of_le_of_lt bot_le hq.1,hq.2⟩
      simp [integrand45,segment45,hq,hq']
    simp [segment45,hq]
  have hr (ω) : startRead (Y l) (heatTest t φ) ω =
      massRead (heatTest (l+t) φ) l (Y l ω) := by
    apply integral_congr_ae
    filter_upwards with y
    simpa only [add_zero] using (heat_translate l 0 t y φ).symm
  filter_upwards [he,prev,white_local45 W le_self_add hj hk e,
    white_relative45 hk hi,h0] with ω hw hp hd hi' hz
  rw [hw,hr,hp,hi' t,hd,hz,Pi.zero_apply]
  ring

theorem restart_white_states45 (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (ht : l+h ≤ T) :
    states (Shift.white W l) h valid_line45 (Y l) (noneInserted (restart F l))
      (later l c) (later l v) (later l Y) := by
  constructor
  · intro t
    change Measurable[restart F l t] (Y (l+t))
    rw [restart,Shift.const]
    exact hy.1 _
  intro t h' φ hf
  have pc' : PredictableField (restart F l) (later l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  have hJ := physical (Shift.white W l) valid_line45 h' pc' hL
    (fun s => hc (l+s)) (field_at_cut45 ht hv) hf
  have e : onD (spatialDomain none) (later l v) = later l v := by
    funext s ω y
    simp [onD,spatialDomain]
  rw [e] at hJ
  have hread := restart_white_formula45 hy pc hL hc hv ((add_le_add_right h' l).trans ht) hf hJ
  filter_upwards [hread] with ω hw
  simpa [table_read,Theory11.White43.reading,Theory11.White43.input,
    insertStart,impulseRead,Finset.univ_eq_empty,stableTest,later] using hw

end Unified.DotTakeover.L44
