import L43.DensityMove

/-! A density is carried on the moving graph, up to the same
space-time null set as in the two original source hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S s t l h : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open DensityCut
variable {z : Stage} {w : Field Ω} {Z : State Ω} {W : WhiteNoise P F}

structure GraphSource (F : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0) (G : Set (ℝ≥0 × ℝ))
    (q r : Emission Ω) : Prop where
  left : Density F P T q
  right : Density F P T r
  sqLeft : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)
  sqRight : ∀ᵐ ω ∂P, MemLp (fun p => r (ω,p)) 2 (box T univ)
  order : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
    0 ≤ q (ω,p) ∧ q (ω,p) ≤ r (ω,p) ∧ (p ∉ G → q (ω,p) = 0)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem GraphSource.segment (g : GraphSource F P T G q r) (hl : z.last ≤ T)
    (fit : Fits G z) (hx : Measurable[F z.cut] ξ) (hy : Measurable[F z.cut] ν)
    (hi : under P ξ ν) (hs : onWindow P ξ z.domain) :
    PairData (restart F z.cut) P z.domain z.length ξ ν
      (laterSource z.cut q) (laterSource z.cut r) := by
  refine ⟨FiniteTable.start_known hx,FiniteTable.start_known hy,hi,hs,
    segment_density hl g.left,segment_density hl g.right,
    segment_square hl g.sqLeft,segment_square hl g.sqRight,?_⟩
  filter_upwards [g.order] with ω hw
  filter_upwards [later_ae (l := z.cut) (h := z.length) hl hw,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht
  refine ⟨hp.1,hp.2.1,fun hn => hp.2.2 fun e => hn ?_⟩
  exact (fit.inside (z.cut+p.1) ⟨lt_add_of_pos_right _ ht.1.1,
    add_le_add_right ht.1.2 _⟩ p.2).mp e

def densityLaw (D : MarkedPRM a P F) (c : Field Ω) (q : Emission Ω) : SegmentLaw Ω :=
  fun z η w Z => ∃ hq : Density (restart F z.cut) P z.length (laterSource z.cut q),
    StableEvolution (Shift.prm D z.cut) (some z.domain) z.length (rel z.cut c) w η
      (originalSources (.density .empty (laterSource z.cut q) hq)) Z

def densityLoad (q : Emission Ω) (z : Stage) (t : ℝ≥0) (φ : ℝ → ℝ) :=
  sourceRead t ((openInterval z.domain).test Wiener t φ) (afterSource z.cut q)

omit [IsProbabilityMeasure P] m in
theorem density_shift (z : Stage) (s : ℝ≥0) (φ : ℝ → ℝ) (q : Emission Ω) :
    densityLoad q z (z.cut+s) φ = sourceRead s ((openInterval z.domain).test Wiener s φ)
      (laterSource z.cut q) := by
  funext ω
  rw [densityLoad,after_read]
  unfold sourceRead
  apply integral_congr_ae
  filter_upwards with p
  rw [shiftBox,shift_test]

omit [IsProbabilityMeasure P] in
theorem density_load_zero : Signed43.NoLoad P steps (densityLoad (0 : Emission Ω)) := by
  intro z _ t _ φ _
  filter_upwards with ω
  simp [densityLoad,sourceRead,afterSource]

end Unified.Theory11.Restart43
