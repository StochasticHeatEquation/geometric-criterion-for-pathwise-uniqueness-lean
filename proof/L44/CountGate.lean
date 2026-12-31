import L44.Inputs
import Unified.PoissonUnit

/-! A predictable exhaustion by counts of strictly earlier physical marks.
The current mark is never included in its own past. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}


open TopologicalSpace

def countedWindow (W : Stable.Window a) (s : ℝ≥0) : Stable.Window a where
  carrier := W.carrier ∩ {p : Point | p.1 ≤ s}
  measurable := W.measurable.inter (measurableSet_le measurable_fst measurable_const)
  finite := (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr W.finite) |>.ne

def countGate (W : Stable.Window a) (n : ℕ) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ j : ℕ, denseSeq ℝ≥0 j < t → D.count (countedWindow W (denseSeq ℝ≥0 j)) ω ≤ n

theorem countGate_pred (W : Stable.Window a) (n : ℕ) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | countGate D W n p.1 p.2} := by
  let f := denseSeq ℝ≥0
  let A (j : ℕ) := {ω | n < D.count (countedWindow W (f j)) ω}
  have e : {p : ℝ≥0 × Ω | countGate D W n p.1 p.2} =
      (⋃ j : ℕ, Ioi (f j) ×ˢ A j)ᶜ := by
    ext p
    simp [countGate,A,f]
  rw [e]
  refine (MeasurableSet.iUnion fun j => measurableSet_predictable_Ioi_prod ?_).compl
  exact measurableSet_lt measurable_const
    (D.past (f j) (countedWindow W (f j)) (fun _ h => h.2))

def Recorded (W : Stable.Window a) (ω : Ω) : Prop :=
  ∀ j, D.N ω (countedWindow W (denseSeq ℝ≥0 j)).carrier =
    (D.count (countedWindow W (denseSeq ℝ≥0 j)) ω : ℝ≥0∞)

theorem recorded_ae (W : Stable.Window a) : ∀ᵐ ω ∂P, Recorded D W ω :=
  ae_all_iff.mpr fun j => D.version (countedWindow W (denseSeq ℝ≥0 j))

theorem gate_exhaust (W : Stable.Window a) :
    ∀ᵐ ω ∂P, ∀ t, countGate D W (D.count W ω) t ω := by
  filter_upwards [recorded_ae D W,D.version W] with ω h he t j _
  have hz : D.N ω (countedWindow W (denseSeq ℝ≥0 j)).carrier ≤ D.N ω W.carrier :=
    measure_mono inter_subset_left
  rw [h j,he] at hz
  exact_mod_cast hz

theorem gate_before {W : Stable.Window a} {t : ℝ≥0} {ω : Ω} {p : Point} {n : ℕ}
    (hr : Recorded D W ω) (hg : countGate D W n t ω) (hp : p ∈ W.carrier)
    (ht : p.1 < t) (hpos : 1 ≤ D.N ω {p}) :
    ∀ j, denseSeq ℝ≥0 j < p.1 → D.count (countedWindow W (denseSeq ℝ≥0 j)) ω + 1 ≤ n := by
  intro j hj
  let f := denseSeq ℝ≥0
  have hD : Dense (range f) := denseRange_denseSeq _
  obtain ⟨_,⟨k,rfl⟩,hl,hk⟩ := hD.exists_between ht
  let X := (countedWindow W (f j)).carrier
  have e : Disjoint X {p} := by
    apply disjoint_singleton_right.mpr
    exact fun h => hj.not_ge h.2
  have sub : X ∪ {p} ⊆ (countedWindow W (f k)).carrier := by
    rintro x (h|h)
    · exact ⟨h.1,h.2.trans (hj.trans hl).le⟩
    rw [mem_singleton_iff] at h
    subst x
    exact ⟨hp,hl.le⟩
  have hv : D.N ω X + 1 ≤ D.N ω (countedWindow W (f k)).carrier := by
    refine (add_le_add_right hpos (D.N ω X)).trans ?_
    rw [← measure_union e (measurableSet_singleton p)]
    exact measure_mono sub
  unfold X f at hv
  rw [hr j,hr k] at hv
  exact (show D.count (countedWindow W (f j)) ω + 1 ≤ D.count (countedWindow W (f k)) ω
    from by exact_mod_cast hv).trans (hg k hk)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.countGate_pred
#print axioms Unified.DotTakeover.L44.gate_exhaust
#print axioms Unified.DotTakeover.L44.gate_before
