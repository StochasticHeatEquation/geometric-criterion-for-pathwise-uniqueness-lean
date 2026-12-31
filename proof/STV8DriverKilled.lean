import STV8DriverElapsed
import Unified.L15Boundary.WindowClock
import KilledDom45

/-! Consume the actual L43 evolution in its native elapsed coordinates.
The observable mass and test use the càdlàg versions. L17's same-state
mass and test identities are established at each deterministic time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph fits_window transition)
open DS5.RealRows.Sign.Elapsed (atCut future)
variable
    {u₀ : Trial P F q H a K A (s J)}
    {ν : Ω → State} {M : ℝ≥0 → Ω → ℝ} {hk : 0 < K} {small : s J ≤ 1/8}
set_option synthInstance.maxSize 820


def initial (u₀ : Trial P F q H a K A (s J)) (ν : Ω → State) (w : Ω) : State :=
  (ν w).restrict (window u₀.t u₀.x K q J u₀.t)

/-- The two L43 receipts for the same forward path, and the physical
unrestricted mass identification. -/
structure Killed (V : MarkedPRM j P F) (u₀ : Trial P F q H a K A (s J))
    (ν : Ω → State) (M : ℝ≥0 → Ω → ℝ) where
  steps : List Unified.DotTakeover.L44.Stage
  cal : Calendar45
  c : ℝ≥0 → Ω → ℝ → ℝ
  u : ℝ≥0 → Ω → ℝ → ℝ
  w : ℝ≥0 → Ω → ℝ → ℝ
  X : ℝ≥0 → Ω → State
  Y : ℝ≥0 → Ω → State
  I : ℝ≥0 → Ω → ℝ
  checked : Checked45 P (atCut F u₀.t) (stable45 (future V u₀.t))
    (graph u₀.x K q J) steps (2-u₀.t) c u (initial u₀ ν) X cal
  free : Domination45 P (atCut F u₀.t) (stable45 (future V u₀.t))
    (2-u₀.t) c w ν X Y I
  link : ∀ t ≤ 2-u₀.t, M t =ᵐ[P] RegularizedBounds.mass Y t

namespace Killed
variable (d : Killed V u₀ ν M) (hk : 0 < K) (small : s J ≤ 1/8)

def origin : Origin Ω K q J :=
  ⟨u₀.t,u₀.x,u₀.tx,ν,fun r => d.X (r-u₀.t),hk,small⟩

def live (r : ℝ≥0) := regular45 d.X (2-u₀.t) (r-u₀.t)

variable [F.IsComplete P]
def noise (v : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  if h : v ∈ Icc u₀.t 2 then
    (d.checked.terminal (v-u₀.t) (tsub_le_tsub_right h.2 u₀.t)).choose
  else 0

theorem terminal (hv : v ∈ Icc u₀.t 2) :
    At45 P (atCut F u₀.t) (stable45 (future V u₀.t)) (graph u₀.x K q J)
      (2-u₀.t) d.c d.u (initial u₀ ν) d.X d.cal (v-u₀.t) (d.noise v) := by
  simp only [noise,hv,↓reduceDIte]
  exact (d.checked.terminal (v-u₀.t) (tsub_le_tsub_right hv.2 u₀.t)).choose_spec

def read (v r : ℝ≥0) :=
  plus45 (initial u₀ ν) (d.cal.weight (v-u₀.t)) (d.noise v) (r-u₀.t)

omit [F.IsComplete P] in
theorem same (hr : r ∈ Icc u₀.t 2) :
    ∀ᵐ z ∂P, ((d.origin hk small).ν r z).toMeasure = (d.X (r-u₀.t) z).toMeasure := by
  by_cases e : r = u₀.t
  · subst r
    filter_upwards [d.checked.equation.initial] with z hx
    rw [tsub_self,hx]
    exact (d.origin hk small).entry z
  filter_upwards [d.checked.supported (tsub_le_tsub_right hr.2 u₀.t)] with z hz
  have er : r ≠ (d.origin hk small).t := e
  simp only [Origin.ν,er,↓reduceIte,FiniteMeasure.restrict_measure_eq]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [hz] with y hy
  have h := fits_window hy u₀.t
  rw [add_tsub_cancel_of_le hr.1] at h
  exact h

omit [F.IsComplete P] in
theorem version (hr : r ∈ Icc u₀.t 2) :
    d.live r =ᵐ[P] (d.origin hk small).mass r := by
  filter_upwards [d.same hk small hr,d.checked.regular.version _ (tsub_le_tsub_right hr.2 u₀.t)] with z hs hv
  rw [Origin.mass,hs]
  exact hv.symm

theorem paired (hv : v ∈ Icc u₀.t 2) (hr : r ∈ Icc u₀.t v) :
    d.read v r =ᵐ[P] (d.origin hk small).test v r := by
  have a := tsub_le_tsub_right hr.2 u₀.t
  have b := tsub_le_tsub_right hv.2 u₀.t
  refine ((d.terminal hv).survival _ a).trans ?_
  filter_upwards [d.checked.supported (a.trans b),d.same hk small (r:=r) ⟨hr.1,hr.2.trans hv.2⟩] with z hz hs
  rw [Origin.test,hs]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  have e := transition a b hy
  rw [add_tsub_cancel_of_le hr.1,add_tsub_cancel_of_le hv.1] at e
  exact e

omit [F.IsComplete P] in
theorem right : Right P u₀.t 2 d.live := by
  refine ae_of_all _ fun z r _ => ?_
  have h := isRightContinuous_iff_continuousWithinAt_Ici.mp
    (d.checked.regular.cadlag z).isRightContinuous (r-u₀.t)
  have c : Continuous (fun u : ℝ≥0 => u-u₀.t) := by simp only [NNReal.sub_def]; fun_prop
  exact h.comp (f:=fun u : ℝ≥0 => u-u₀.t) (x:=r)
    (s:=Icc u₀.t 2 ∩ Ioi r) c.continuousWithinAt (fun u hu => tsub_le_tsub_right hu.2.le u₀.t)

omit [F.IsComplete P] in
theorem below (hr : r ∈ Icc u₀.t 2) : d.live r ≤ᵐ[P] M (r-u₀.t) := by
  have le := tsub_le_tsub_right hr.2 u₀.t
  filter_upwards [d.free.simultaneous,(d.link _ le).trans (d.free.version _ le)] with z hz eq
  rw [eq]
  exact hz.2 _ le

end Killed
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Killed.version
#print axioms DS5.RealRows.Sign.Killed.paired
#print axioms DS5.RealRows.Sign.Killed.right
#print axioms DS5.RealRows.Sign.Killed.below

