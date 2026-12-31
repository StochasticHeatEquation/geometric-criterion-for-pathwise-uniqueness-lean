import L43.DensityWLaw

/-! The nonzero right input restarts at its own state, not at a copy. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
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


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

open Unified.Theory11.Merge43

theorem white_density_piece (ht : z.last ≤ T) (fit : Fits G z) (hz : z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (src : GraphSource F P T G q r)
    (hy : mixed_states W T valid_line45 ν (noneInserted F) r c v Y)
    (hv : evolves W T valid_line45 ν (noneInserted F) r c v)
    (hx : Measurable[F z.cut] ξ) (hi : under P ξ (Y z.cut))
    (hs : onWindow P ξ z.domain) :
    ∃ w Z, Piece F P z (whiteDensityLaw W c q) v ξ Y w Z := by
  have hI : ValidDomain (some z.domain) := by
    rintro I e
    exact (Option.some.inj e) ▸ hz
  let data := src.segment ht fit hx (hy.1 z.cut) hi hs
  let N := noneInserted (restart F z.cut)
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  have f := rank_actual (Shift.white W z.cut)
  have cmp := projected (T := z.length) (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL b f.read
    (fun k => Bridge.coordinatePair (Smooth.frame k) P (restart F z.cut)) f.heat f.pastRows
  have hv' := density_white_equation hy pc hL hc src.right hv (l := z.cut) (h := z.length) ht
  have hy' := density_white_states hy pc hL hc src.right hv.1 (l := z.cut) (h := z.length) ht
  obtain ⟨w,hw⟩ := mixed_exists (Shift.white W z.cut) hI p hL b data.x N data.left
  obtain ⟨ord,Z,K,hZ,hK,meas⟩ := mixed_tables (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL b cmp data.x data.y data.support
    (ae_of_all _ fun _ => ae_of_all _ mem_univ) hi
    (fun t _ => empty_supported _ t) (fun t _ => empty_supported _ t)
    (Signed43.empty_below N) data.left data.right data.sqLeft data.sqRight
    (data.source.mono fun _ e => e.mono fun _ hp => hp.2.2) (carried_free _)
    (data.source.mono fun _ e => e.mono fun _ hp => ⟨hp.1,hp.2.1⟩) hw hv'
  have hw' := (evolves_iff (Shift.white W z.cut) hI p hL b).mpr hw
  have pred := domain_pred (spatialDomain_meas (some z.domain)) hw.1.pred
  have field : stripOrder P z.length (onD (spatialDomain (some z.domain)) w)
      (later z.cut v) := strip_order ord
  refine ⟨_,Z,⟨hI,w,hw',hZ,rfl⟩,?_,hZ.1,pred,
    square_of_order pred field (white_square45 hv'.1),
    fun s he => hZ.support p hL b hw.1 he,field,?_⟩
  · exact (hZ.opening p hL b hw.1 hs (empty_supported _ _)).trans
      (EventuallyEq.of_eq (Signed43.empty_opening ξ))
  intro s he
  filter_upwards [meas s he,mixed_states_unique p hL b hv' hv' hK hy' he] with ω hω e
  rwa [e] at hω

end Unified.Theory11.Restart43
