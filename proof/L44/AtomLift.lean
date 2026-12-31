import L44.CountGate

/-! Pass nonnegative order through the actual atoms of an arbitrary
finite intensity window. A deterministic implication about strictly
earlier marks suffices. No time slice of a mild field is postulated. -/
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

def orderedAt (u v : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (t : ℝ≥0) (x : ℝ) :=
  0 ≤ u t ω x ∧ u t ω x ≤ v t ω x

def earlierAtoms (N : Measure Point) (E : Set Point) (t : ℝ≥0)
    (u v : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) : Prop :=
  ∀ p : Point, p ∈ E → N {p} ≠ 0 → p.1 ∈ Ioo 0 t →
    orderedAt u v ω p.1 p.2.1

def throughAtoms (N : Measure Point) (E : Set Point) (t : ℝ≥0)
    (u v : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) : Prop :=
  ∀ p : Point, p ∈ E → N {p} ≠ 0 → p.1 ∈ Ioc 0 t →
    orderedAt u v ω p.1 p.2.1

def PastRule (E : Set Point) (T : ℝ≥0) (u v : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ,
    earlierAtoms (D.N ω) E z.1 u v ω → orderedAt u v ω z.1 z.2

theorem order_at_atoms (hu' : PredictableField F u) (hv : PredictableField F v)
    (ho : stripOrder P T u v) :
    ∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω := by
  have h1 : PredictableField F (fun t ω y => |u t ω y|) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hu'
    exact continuous_abs.measurable.comp h
  have h2 : PredictableField F (fun t ω y => max (u t ω y) (v t ω y)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have a1 : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hu'
    have a2 : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
    exact a1.max a2
  have e1 := predictable_equal_at_atoms D (T := T) h1 hu'
    (ho.mono fun _ h => h.mono fun _ hz => abs_of_nonneg hz.1)
  have e2 := predictable_equal_at_atoms D (T := T) h2 hv
    (ho.mono fun _ h => h.mono fun _ hz => max_eq_right hz.2)
  filter_upwards [e1,e2] with ω ho1 ho2 p _ hp ht
  exact ⟨(abs_nonneg _).trans_eq (ho1 p hp ht),(le_max_left _ _).trans_eq (ho2 p hp ht)⟩

open Classical in
def gateField (W : Stable.Window a) (n : ℕ) (u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω)
    (y : ℝ) := if countGate D W n t ω then u t ω y else 0

theorem gateField_pred (W : Stable.Window a) (n : ℕ) (hp : PredictableField F u) :
    PredictableField F (gateField D W n u) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hp
  exact Measurable.ite (measurable_fst (countGate_pred D W n)) h measurable_const

theorem gate_order (W : Stable.Window a) (hu' : PredictableField F u)
    (hv : PredictableField F v) (rule : PastRule D W.carrier T u v) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, countGate D W n z.1 ω → orderedAt u v ω z.1 z.2 := by
  classical
  induction n with
  | zero =>
    filter_upwards [recorded_ae D W,D.all_atoms_ge_one,rule] with ω hr ha hw
    filter_upwards [hw] with z hz hg
    apply hz
    intro p hp hat ht
    have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
    obtain ⟨_,⟨j,rfl⟩,_,hj⟩ := hd.exists_between ht.1
    exact False.elim (Nat.not_succ_le_zero _ (gate_before D hr hg hp ht.2 (ha p hat) j hj))
  | succ n ih =>
    have h : stripOrder P T (gateField D W n u) (gateField D W n v) := by
      filter_upwards [ih] with ω hw
      filter_upwards [hw] with z hz
      by_cases he : countGate D W n z.1 ω
      · simpa only [gateField,ite_eq_left he,orderedAt] using hz he
      simp [gateField,he]
    have hm := order_at_atoms D (gateField_pred D W n hu') (gateField_pred D W n hv) h
    filter_upwards [recorded_ae D W,D.all_atoms_ge_one,rule,hm] with ω hr ha hw hω
    filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz he hg
    apply hz
    intro p hp hat ht
    have hgate : countGate D W n p.1 ω := fun j hj =>
      Nat.le_of_succ_le_succ (gate_before D hr hg hp ht.2 (ha p hat) j hj)
    have hh := hω p (mem_univ _) hat ⟨ht.1,ht.2.le.trans he.1.2⟩
    simpa only [orderedAt,gateField,ite_eq_left hgate] using hh

theorem atom_lift (W : Stable.Window a) (hu' : PredictableField F u)
    (hv : PredictableField F v) (rule : PastRule D W.carrier T u v) :
    stripOrder P T u v ∧ ∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω := by
  have h : stripOrder P T u v := by
    filter_upwards [ae_all_iff.mpr (gate_order D W hu' hv rule),gate_exhaust D W] with ω ho hc
    exact (ho (D.count W ω)).mono fun z hz => hz (hc z.1)
  exact ⟨h,order_at_atoms D hu' hv h⟩

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.order_at_atoms
#print axioms Unified.DotTakeover.L44.gateField_pred
#print axioms Unified.DotTakeover.L44.gate_order
#print axioms Unified.DotTakeover.L44.atom_lift
