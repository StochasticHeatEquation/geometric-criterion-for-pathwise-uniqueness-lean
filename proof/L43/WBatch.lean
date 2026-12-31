import L43.BothBatch

/-! The two ordered tables can differ. At each deterministic terminal
prefix recover their two post-noise states before adding either batch. -/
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

theorem white_batch (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hν : Measurable[F 0] ν) (hi : under P ξ ν)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B')
    (hy : states W T valid_line45 ν B' c v Y)
    (hv : WhiteTable W T valid_line45 ν B' c v)
    (g : Scheduled F P G r T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
      u v (openingMass ξ B) X Y) (hs : s ≤ T) : BeforeBoth P B B' s (X s) (Y s) := by
  have h0 := opening hy pc hL hc hv.1 (ae_of_all _ fun _ => ae_of_all _ mem_univ)
    (ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ)
  refine batch_recover plan hx hν hi g h0 ?_ hs
  intro z hz fit w Z hw b _ hb
  obtain ⟨hI,d,hd,hZ,rfl⟩ := hw
  have ht := plan.le hz
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have bd : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  have f := rank_actual (Shift.white W z.cut)
  have cmp := projected (T := z.length) (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL bd f.read
    (fun k => Bridge.coordinatePair (Smooth.frame k) P (restart F z.cut)) f.heat f.pastRows
  have eqv : equation W T valid_line45 ν B' c v :=
    (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mpr hv
  have eqd : equation (Shift.white W z.cut) z.length hI (X z.cut)
      (FiniteTable.window z.cut z.length B) (later z.cut c) d :=
    (physical_iff _ (stable_heat_restricts _) (restrict_multiplier _ p hL bd)).mpr hd
  have hv' := table_white_equation hy pc hL hc eqv (l := z.cut) (h := z.length) ht
  have hy' := table_white_states hy pc hL hc hv.1 (l := z.cut) (h := z.length) ht
  have sup (t : ℝ≥0) (hle : t ≤ z.length) :
      SupportedAt P (some z.domain) (FiniteTable.window z.cut z.length B) t := by
    filter_upwards [FiniteTable.supported (l := z.cut) (h := z.length)
      (inside_stage ha ht fit)] with ω hw i he
    exact hw i (he.le.trans (WithTop.coe_le_coe.mpr hle))
  have le : z.cut ≤ T := le_self_add.trans ht
  have hd0 : onWindow P (X z.cut) z.domain :=
    (g.supported _ le).mono fun _ h => h.mono fun x hx => fit.left x hx
  exact prior_pair (Shift.white W z.cut) hI valid_line45 (subset_univ _)
    p hL bd cmp (start_known (g.adapted z.cut)) (start_known (hy.1 z.cut))
    hd0 (ae_of_all _ fun _ => ae_of_all _ mem_univ) (g.measures _ le) sup
    (fun _ _ => ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ)
    (FiniteTable.ordered ht ho) eqd hv' hZ hy' hb

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_batch
