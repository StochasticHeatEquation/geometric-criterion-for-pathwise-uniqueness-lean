import L44.One
import L44.Interval

/-! A finite list in reverse temporal order. Each entry records the actual
cut, the duration of the next segment and its new open interval. The graph
keeps its old value at a cut and expands immediately to its right. -/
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
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} 
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


structure Stage where
  cut : ℝ≥0
  length : ℝ≥0
  domain : ℝ × ℝ

def Stage.last (z : Stage) := z.cut + z.length

structure Fits (G : Set (ℝ≥0 × ℝ)) (z : Stage) : Prop where
  left : ∀ x, (z.cut,x) ∈ G → x ∈ (openInterval z.domain).V
  inside : ∀ t ∈ Ioc z.cut z.last, ∀ x, (t,x) ∈ G ↔ x ∈ (openInterval z.domain).V

inductive Plan (G : Set (ℝ≥0 × ℝ)) : List Stage → ℝ≥0 → Prop where
  | start : Plan G [] 0
  | next {r : List Stage} {z : Stage} :
      Plan G r z.cut → 0 < z.length → Fits G z → Plan G (z :: r) z.last

variable {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage} {X Y Z : ℝ≥0 → Law Ω}
    {w : ℝ≥0 → Ω → ℝ → ℝ} {l h : ℝ≥0}

theorem Plan.le (hp : Plan G r T) (hz : z ∈ r) : z.last ≤ T := by
  induction hp with
  | start => simp at hz
  | next _ _ _ ih =>
    rcases List.mem_cons.mp hz with e|e
    · subst z
      exact le_rfl
    exact (ih e).trans le_self_add

/-- The same actual global field and state process are used in every
absolute-time equation. The local equation is also retained at every
deterministic prefix, with its original shifted noise. -/
structure Record (z : Stage) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Law Ω) : Prop where
  equation : Step D z.cut z.last z.domain U c u X
  localLaw : ∃ w Z,
    SectionLaw (Shift.prm D z.cut) z.length z.domain U (later z.cut c) w (X z.cut) Z ∧
    (∀ s ≤ z.length, Z s = X (z.cut+s)) ∧
    (∀ s, 0 < s → s ≤ z.length → w s = u (z.cut+s))

structure Run (G : Set (ℝ≥0 × ℝ)) (r : List Stage) (T : ℝ≥0) (U : Set ℝ)
    (c u v : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (X Y : ℝ≥0 → Law Ω) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  starts : X 0 = ξ
  pred : PredictableField F u
  square : Square P T univ u
  supported : ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, (t,x) ∈ G
  fields : stripOrder P T u v
  measures : ∀ t ≤ T, under P (X t) (Y t)
  segments : ∀ z ∈ r, Record D z U c u X

omit m in
theorem append_mark (l t b : ℝ≥0) (h : t ≤ b) (U : Set ℝ)
    (c u w : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :
    absoluteMark l t U c (appendAt b u w) f = absoluteMark l t U c u f := by
  unfold absoluteMark
  congr 1
  funext p
  by_cases hp : p.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi 0
  · rw [markPart,markPart,indicator_of_mem hp,indicator_of_mem hp]
    simp only [weighted,scalarRead,earlier u w (hp.1.2.trans h)]
  rw [markPart,markPart,indicator_of_notMem hp,indicator_of_notMem hp]

theorem record_append (ho : Record D z U c u X) (he : z.last ≤ l)
    (w : ℝ≥0 → Ω → ℝ → ℝ) (Z : ℝ≥0 → Law Ω) :
    Record D z U c (appendAt l u w) (appendAt l X Z) := by
  have hc' : z.cut ≤ l := le_self_add.trans he
  constructor
  · intro s hs φ hφ B hB
    have e := hs.2.trans he
    dsimp only
    rw [append_mark _ _ _ e,earlier X Z e,earlier X Z hc']
    exact ho.equation s hs φ hφ B hB
  obtain ⟨w',Z',law,h1,h2⟩ := ho.localLaw
  rw [earlier X Z hc']
  refine ⟨w',Z',law,fun s hs => ?_,fun s ht hs => ?_⟩
  · rw [earlier X Z ((add_le_add_right hs z.cut).trans he)]
    exact h1 s hs
  rw [earlier u w ((add_le_add_right hs z.cut).trans he)]
  exact h2 s ht hs

omit [IsProbabilityMeasure P] in
theorem append_square (hx : Square P l univ u) (hz : Square P h univ w) :
    Square P (l+h) univ (appendAt l u w) := by
  have he : (box (l+h) univ).restrict {p : ℝ≥0 × ℝ | l < p.1}ᶜ = box l univ := by
    rw [box,Measure.restrict_restrict (measurableSet_lt measurable_const measurable_fst).compl,box]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_compl_iff,mem_ofPred_eq,not_lt,mem_prod,mem_Ioc]
    exact ⟨fun e => ⟨⟨e.2.1.1,e.1⟩,e.2.2⟩,fun e => ⟨e.1.2,⟨e.1.1,e.1.2.trans le_self_add⟩,e.2⟩⟩
  have hh : MeasurableSet {p : ℝ≥0 × ℝ | l < p.1} := measurableSet_lt measurable_const measurable_fst
  filter_upwards [hx,hz] with ω a b
  rw [← Measure.restrict_add_restrict_compl (μ := box (l+h) univ) hh,he,← translate_box]
  apply MemLp.add_measure
  · rw [(shiftBox_embed l).memLp_map_measure_iff]
    apply b.ae_eq
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p e
    simp only [Function.comp_apply,vecTest,shiftBox,after_cut l u w e.1.1]
  apply a.ae_eq
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p e
  simp only [vecTest,earlier u w e.1.2]

end Unified.DotTakeover.L44
