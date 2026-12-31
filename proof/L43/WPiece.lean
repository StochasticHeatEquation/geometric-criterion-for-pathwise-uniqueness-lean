import L43.WLaw

/-! Compare on each cut directly against the specified free solution.
The bridge facts are obtained for the actual white noise on that cut. -/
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


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


open Unified.Theory11.Merge43

theorem white_piece (ht : z.last ≤ T) (fit : Fits G z) (hz : z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν B' c v Y)
    (hv : equation W T valid_line45 ν B' c v)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B')
    (hx : Measurable[F z.cut] ξ) (hi : under P ξ (Y z.cut))
    (hs : onWindow P ξ z.domain) :
    ∃ w Z, Piece F P z (whiteLaw W c B) v ξ Y w Z := by
  have hI : ValidDomain (some z.domain) := by
    rintro I e
    exact (Option.some.inj e) ▸ hz
  let N := FiniteTable.window z.cut z.length B
  let N' := FiniteTable.window z.cut z.length B'
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  have f := rank_actual (Shift.white W z.cut)
  have cmp := projected (T := z.length) (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL b f.read
    (fun k => Bridge.coordinatePair (Smooth.frame k) P (restart F z.cut)) f.heat f.pastRows
  have hv' := table_white_equation hy pc hL hc hv (l := z.cut) (h := z.length) ht
  have hy' := table_white_states hy pc hL hc hv.1 (l := z.cut) (h := z.length) ht
  have sup (t : ℝ≥0) (hle : t ≤ z.length) : SupportedAt P (some z.domain) N t := by
    filter_upwards [FiniteTable.supported (l := z.cut) (h := z.length)
      (inside_stage ha ht fit)] with ω hw i he
    exact hw i (he.le.trans (WithTop.coe_le_coe.mpr hle))
  have sup' (t : ℝ≥0) : SupportedAt P none N' t :=
    ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ
  obtain ⟨w,hw⟩ := table_exists (Shift.white W z.cut) z.length hI p hL b (start_known hx) N
  obtain ⟨ord,Z,K,hZ,hK,meas⟩ := tables (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL b cmp (start_known hx) (start_known (hy.1 z.cut)) hs
    (ae_of_all _ fun _ => ae_of_all _ mem_univ) hi sup (fun t _ => sup' t)
    (FiniteTable.ordered ht ho) hw hv'
  have hw' := (physical_iff _ (stable_heat_restricts (some z.domain))
    (restrict_multiplier _ p hL b)).mp hw
  have pred := domain_pred (spatialDomain_meas (some z.domain)) hw.1.pred
  have field : stripOrder P z.length (onD (spatialDomain (some z.domain)) w)
      (later z.cut v) := strip_order ord
  refine ⟨_,Z,⟨hI,w,hw',hZ,rfl⟩,?_,hZ.1,pred,
    square_of_order pred field (white_square45 hv'.1),
    fun s he => white_support hZ p hL b hw.1 he,field,?_⟩
  · filter_upwards [opening hZ p hL b hw.1 hs (sup _ bot_le)] with ω he
    rw [he,openingMass]
    change ξ ω + impulseAt (FiniteTable.window z.cut z.length B) ω
      ((0:ℝ≥0) : WithTop ℝ≥0) = ξ ω
    rw [FiniteTable.batch,ite_eq_right (fun hi => lt_irrefl _ hi.1),add_zero]
  intro s he
  filter_upwards [meas s he,unique_states p hL b hv' hv' hK hy' he] with ω hω e
  rwa [e] at hω

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_piece
