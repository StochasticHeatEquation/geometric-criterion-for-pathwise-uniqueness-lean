import L43.WShiftRow

/-! The finite source on the original Gaussian clock. The deterministic
input at relative time zero consists precisely of the previous state. -/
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


theorem spread_free_line (μ : FiniteMeasure ℝ) (d x : ℝ) :
    Spread.run none μ d x = HeatStart.evolve μ d x := by
  unfold Spread.run HeatStart.evolve
  apply integral_congr_ae
  filter_upwards with y
  simp only [analyticKernel]
  rw [← neg_sub x y,heatKernel_neg]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_table_output (B : Inserts F n) (ν : Law Ω) (T : ℝ≥0) (ω : Ω) :
    ⇑(output freeHeat B ν T ω) =ᵐ[Clock.spaceTime T] white_start valid_line45 ν B ω := by
  have he : ⇑(output freeHeat B ν T ω) =ᵐ[Clock.spaceTime T] beforeInput B (startFlow ν) impulseFlow ω :=
    output_eq freeHeat B freeK free_meas free_atom ν T ω
  refine he.trans ?_
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hpos : ((0 : ℝ≥0) : Impulse.Time) < (p.1.toNNReal : Impulse.Time) :=
    WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hp.1)
  simp only [white_start,Spread.raw,Spread.early_eval,ite_eq_left hpos,
    show ((0:ℝ≥0) : Impulse.Time).untopA = 0 from rfl,NNReal.coe_zero,sub_zero,
    spread_free_line,beforeInput,startFlow,impulseFlow]

theorem white_prefix (hv : equation W T valid_line45 ν B c v)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (ht : t ≤ T) : equation W t valid_line45 ν B c v := by
  have h := (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mp hv
  exact (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mpr
    ⟨short_mem h.1 ht,fun _ he => h.2 _ (he.trans ht)⟩

theorem table_white_equation (hy : states W T valid_line45 ν B c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : equation W T valid_line45 ν B c v) (ht : l+h ≤ T) :
    equation (Shift.white W l) h valid_line45 (Y l) (FiniteTable.window l h B)
      (later l c) (later l v) := by
  have h0 := white_prefix hv pc hL hc ht
  have hh : WhiteFree W (l+h) c v Y (fun t => insertStart t (heatTest t) ν B) :=
    fun _ hs => white_reads_table hy pc hL hc hv.1 _ (hs.trans ht)
  have h1 := white_move hh pc hL hc h0.1
    (O := output freeHeat B ν (l+h))
    (R := insertOutput (l+h) (afterInserts l B))
    (Q := output freeHeat (FiniteTable.window l h B) (Y l) h)
    (fun x => ae_of_all _ fun ω => projected_output le_self_add ν B ω x)
    (ae_of_all _ fun ω => by rw [free_output]; exact moved l le_rfl (Y l) B ω)
  have e : onD (spatialDomain none) c = c := by funext s ω y; simp [onD,spatialDomain]
  have e' : onD (spatialDomain none) (later l c) = later l c := by
    funext s ω y
    simp [onD,spatialDomain]
  unfold equation Driven at h0 ⊢
  rw [e,show spatialDomain none = univ from rfl,strip_full45] at h0
  rw [e',show spatialDomain none = univ from rfl,strip_full45]
  refine ⟨field_at_cut45 ht hv.1,?_⟩
  filter_upwards [h1,h0.2] with ω hm he
  exact move_equation l h ω he (white_table_output B ν (l+h) ω)
    (white_table_output _ (Y l) h ω) hm

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.table_white_equation
