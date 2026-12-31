import L43.ForcedSchedule

/-! Read the original masked table on a killed segment in absolute time.
The interval is (cut,terminal] and all co-timed masses enter together. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

local notation "Time" => WithTop ℝ≥0

def tableLoad (I : Inserts F n) (z : Stage) (t : ℝ≥0) (φ : ℝ → ℝ) :=
  impulseRead t (afterInserts z.cut I)
    (impulseTest ((openInterval z.domain).test Wiener t φ))

def tableLaw (c : Field Ω) (I : Inserts F n) : SegmentLaw Ω :=
  fun z η w Z => StableEvolution (Shift.prm D z.cut) (some z.domain) z.length
    (rel z.cut c) w η (.inserted .empty (FiniteTable.window z.cut z.length I)) Z

def withLoad (c : Field Ω) (E : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : GlobalLaw Ω :=
  fun z u X => ForcedStep D z.cut z.last z.domain c u X (E z)

theorem killed_shift (V : Theory10.Window) (l t s : ℝ≥0) (μ : FiniteMeasure ℝ) (φ : ℝ → ℝ) :
    massRead (V.test Wiener (l+s) φ) (l+t) μ = massRead (V.test Wiener s φ) t μ := by
  unfold massRead
  apply integral_congr_ae
  filter_upwards with y
  exact shift_test V l t s y φ

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem killed_after (V : Theory10.Window) (l : ℝ≥0) (hs : s ≤ h)
    (I : Inserts F n) (ω : Ω) (φ : ℝ → ℝ) :
    impulseRead (l+s) (afterInserts l I) (impulseTest (V.test Wiener (l+s) φ)) ω =
      impulseRead s (FiniteTable.window l h I) (impulseTest (V.test Wiener s φ)) ω := by
  let f := fun (r : Time) (μ : FiniteMeasure ℝ) => if r ≤ ((l+s : ℝ≥0) : Time)
    then impulseTest (V.test Wiener (l+s) φ) r μ else 0
  let g := fun (r : Time) (μ : FiniteMeasure ℝ) => if r ≤ (s : Time)
    then impulseTest (V.test Wiener s φ) r μ else 0
  refine after_sum l h I ω f g ?_ ?_ ?_ ?_
  · intro r
    simp [f,impulseTest,massRead]
  · intro r hr μ
    have le := WithTop.coe_le_coe.mpr (add_le_add_right hs l)
    exact ite_eq_right (le.trans_lt hr).not_ge
  · intro μ
    exact ite_eq_right (WithTop.coe_lt_top s).not_ge
  intro t _ _ μ
  simp only [f,g,WithTop.coe_le_coe,add_le_add_iff_left,impulseTest,untop]
  rw [killed_shift V l t s μ φ]

end Unified.Theory11.Restart43
