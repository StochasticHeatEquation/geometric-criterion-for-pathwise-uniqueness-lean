import KilledPlane45

/-! Transfer one unprojected full-line equation to every suffix.
The argument requires no new free-field assumption at the cuts. -/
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


theorem restart_white_equation45
    (hy : states W (l+h) valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : equation W (l+h) valid_line45 ν (noneInserted F) c v) :
    equation (Shift.white W l) h valid_line45 (Y l) (noneInserted (restart F l))
      (later l c) (later l v) := by
  apply (white_equation45 _ _ _ _ _ (field_at_cut45 le_rfl hv.1)).mpr
  have e := (white_equation45 W (l+h) ν c v hv.1).mp hv
  filter_upwards [e,vector_shift45 hy pc hL hc hv.1] with ω hw he
  let M := linked45 W (l+h) ν c v ω
  rw [← he]
  have hc' : ∀ᵐ p ∂Clock.spaceTime (l+h), (l:ℝ) < p.1 →
      slice v ω p = (M - past l M : Space) p := by
    rw [spaceTime_eq] at hw ⊢
    filter_upwards [hw,ae_restrict_of_ae (Lp.coeFn_sub M (past l M)),
      ae_restrict_of_ae (past_ae l M)] with p h1 h2 h3 hp
    rw [h2,Pi.sub_apply,h3,
      indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Iic (l:ℝ) from hp.not_ge),sub_zero]
    exact h1
  have hm : ∀ᵐ p ∂Clock.spaceTime h,
      move l (M - past l M) p = (M - past l M : Space) (tr l p) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (move_ae _ _)
  filter_upwards [transfer l h hc',Theory11.Restart43.strip_eq l h,hm] with p ht hq h3
  have h4 := ht hq.1
  rw [slice,hq.2] at h4
  exact (show slice (later l v) ω p = (M - past l M : Space) (tr l p) by
    simpa only [slice,later,tr,Prod.snd_add,zero_add] using h4).trans h3.symm

end Unified.DotTakeover.L44
