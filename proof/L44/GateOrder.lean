import L44.AtomLift

/-! Interface to deterministic history comparison. The only premise is a
pathwise implication from signs of the strictly earlier raw deposits. -/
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

def markWindow (a : Index) (T : ℝ≥0) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hd : 0 < δ) (M : ℝ) : Stable.Window a where
  carrier := Ioc 0 T ×ˢ U ×ˢ Ioc δ M
  measurable := measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)
  finite := (lt_of_le_of_lt (measure_mono
    (show Ioc 0 T ×ˢ U ×ˢ Ioc δ M ⊆ (upperBand a T hu hb hd).carrier from
      fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩))
    (lt_top_iff_ne_top.mpr (upperBand a T hu hb hd).finite)).ne

def deposit (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (p : Point) : ℝ :=
  p.2.2 * (c p.1 ω p.2.1 * u p.1 ω p.2.1)

def DepositOrder (N : Measure Point) (E : Set Point) (c u v : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) : Prop :=
  ∀ᵐ p ∂N.restrict E, 0 ≤ deposit c u ω p ∧ deposit c u ω p ≤ deposit c v ω p

def HistoryComparison (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u v : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ≤ T,
    DepositOrder (D.N ω) (Ioo 0 t ×ˢ U ×ˢ Ioc δ M) c u v ω →
    ∀ᵐ p ∂box t univ, orderedAt u v ω p.1 p.2

omit [IsProbabilityMeasure P] m in
theorem deposit_order {ω : Ω} {p : Point} (hs : 0 ≤ p.2.2)
    (hn : ∀ t ω x, 0 ≤ c t ω x) (ho : orderedAt u v ω p.1 p.2.1) :
    0 ≤ deposit c u ω p ∧ deposit c u ω p ≤ deposit c v ω p :=
  ⟨mul_nonneg hs (mul_nonneg (hn ..) ho.1),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho.2 (hn ..)) hs⟩

omit [IsProbabilityMeasure P] m in
theorem maximal_past {N : Measure Point} {E : Set Point} {ω : Ω}
    (T : ℝ≥0) (u v : ℝ≥0 → Ω → ℝ → ℝ) :
    ∃ t ≤ T, earlierAtoms N E t u v ω ∧
      ∀ s ≤ T, earlierAtoms N E s u v ω → s ≤ t := by
  let good := {s : ℝ≥0 | s ≤ T ∧ earlierAtoms N E s u v ω}
  have nz : good.Nonempty := ⟨0,bot_le,fun p _ _ h => (h.1.not_ge h.2.le).elim⟩
  have major : ∀ z ∈ good, z ≤ T := fun _ hz => hz.1
  refine ⟨sSup good,csSup_le nz major,?_,fun s hs h => le_csSup ⟨T,major⟩ ⟨hs,h⟩⟩
  intro p hp ha ht
  by_contra bad
  refine ht.2.not_ge (csSup_le nz ?_)
  intro s hs
  exact not_lt.mp fun h => bad (hs.2 p hp ha ⟨ht.1,h⟩)

include hu hb in
theorem past_of_history (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (hh : HistoryComparison D T U δ M c u v) :
    PastRule D (markWindow a T hu hb hd M).carrier T u v := by
  let W := markWindow a T hu hb hd M
  filter_upwards [hh,D.atomic_support] with ω hω ha
  obtain ⟨t,ht,hpast,hmax⟩ := maximal_past (N := D.N ω) (E := W.carrier) (ω := ω) T u v
  have hdep : DepositOrder (D.N ω) (Ioo 0 t ×ˢ U ×ˢ Ioc δ M) c u v ω := by
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem
      (measurableSet_Ioo.prod (hu.prod measurableSet_Ioc))] with p hp h
    have he : p ∈ W.carrier := ⟨⟨h.1.1,h.1.2.le.trans ht⟩,h.2⟩
    exact deposit_order (hd.trans h.2.2.1).le hn (hpast p he hp h.1)
  have field := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp (hω t ht hdep)
  filter_upwards [ae_restrict_of_ae field,ae_restrict_mem
    (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz he hgood
  exact hz ⟨⟨he.1.1,hmax _ he.1.2 hgood⟩,he.2⟩

include hu hb in
theorem history_order (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (hu' : PredictableField F u) (hv : PredictableField F v)
    (hh : HistoryComparison D T U δ M c u v) :
    stripOrder P T u v ∧
      ∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω ∧
        ∀ S ≤ T, DepositOrder (D.N ω) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω := by
  obtain ⟨hs,hm⟩ := atom_lift D (markWindow a T hu hb hd M) hu' hv
    (past_of_history D hu hb hd hn hh)
  refine ⟨hs,?_⟩
  filter_upwards [hm,D.atomic_support] with ω ho ha
  refine ⟨ho,?_⟩
  intro S hS
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem
    (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp h
  exact deposit_order (hd.trans h.2.2.1).le hn
    (ho p (mem_univ _) hp ⟨h.1.1,h.1.2.trans hS⟩)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.maximal_past
#print axioms Unified.DotTakeover.L44.deposit_order
#print axioms Unified.DotTakeover.L44.past_of_history
#print axioms Unified.DotTakeover.L44.history_order
