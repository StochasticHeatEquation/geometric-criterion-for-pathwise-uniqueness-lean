import KilledVector45

/-! Joint identification of the field on the full remaining horizon.
The translated equality is taken in time-space measure. -/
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


theorem vector_shift45 (hy : states W (l+h) valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F (l+h) v) :
    ∀ᵐ ω ∂P, move l (linked45 W (l+h) ν c v ω - past l (linked45 W (l+h) ν c v ω)) =
      linked45 (Shift.white W l) h (Y l) (later l c) (later l v) ω := by
  filter_upwards [ae_all_iff.mpr (fun i => row_read45 hy pc hL hc hv (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← move_inner,
    inner_sub_right,← past_inner,← inner_sub_left]
  exact hw i

theorem strip_full45 (T : ℝ≥0) : Group16Stop.strip T univ = Clock.spaceTime T := by
  rw [Group16Stop.strip,Clock.spaceTime,Measure.restrict_univ,restrict_Ioo_eq_restrict_Ioc]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_start_eq45 (ν : Law Ω) (T : ℝ≥0) (ω : Ω) :
    white_start valid_line45 ν (noneInserted F) ω =ᵐ[Clock.spaceTime T]
      ⇑(Conv.init T (ν ω)) := by
  refine EventuallyEq.trans ?_ (Conv.init_ae _ _).symm
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hpos : ((0 : ℝ≥0) : Impulse.Time) < (p.1.toNNReal : Impulse.Time) :=
    WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hp.1)
  simp only [white_start,Spread.raw,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (if ((0 : ℝ≥0) : Impulse.Time) < (p.1.toNNReal : Impulse.Time)
    then Spread.run none (ν ω) (p.1 - ((0 : ℝ≥0) : Impulse.Time).untopA) p.2 else 0) = _
  rw [ite_eq_left hpos]
  simp only [show ((0 : ℝ≥0) : Impulse.Time).untopA = 0 from rfl,NNReal.coe_zero,sub_zero,Spread.run,analyticKernel,HeatStart.evolve]
  apply integral_congr_ae
  filter_upwards with x
  rw [← neg_sub x p.2,heatKernel_neg]

theorem white_equation45 (W : WhiteNoise P F) (T : ℝ≥0) (ν : Law Ω)
    (c v : ScalarField Ω) (hv : Group16Stop.FieldL2 P F T v) :
    equation W T valid_line45 ν (noneInserted F) c v ↔
      ∀ᵐ ω ∂P, slice v ω =ᵐ[Clock.spaceTime T] ⇑(linked45 W T ν c v ω) := by
  have e : onD (spatialDomain none) c = c := by funext s ω y; simp [onD,spatialDomain]
  unfold equation Driven
  rw [e,show spatialDomain none = univ from rfl,strip_full45,and_iff_right hv]
  apply eventually_congr
  filter_upwards with ω
  apply eventually_congr
  have he : ⇑(linked45 W T ν c v ω) =ᵐ[Clock.spaceTime T]
      fun p => Conv.init T (ν ω) p + walsh45 W T c v ω p := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [he,white_start_eq45 (F := F) ν T ω] with p h1 h2
  rw [h1,h2]
  rfl

end Unified.DotTakeover.L44
