import L43.SourceUnique

/-! Agreement of two schedules, including field values at the real PRM
atoms. The time-zero state is compared before entering the induction. -/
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


omit [IsProbabilityMeasure P] in
theorem boxes_join (ha : ∀ᵐ ω ∂P, ∀ᵐ p ∂box l univ, u p.1 ω p.2 = v p.1 ω p.2)
    (hb : ∀ᵐ ω ∂P, ∀ᵐ p ∂box h univ, u (l+p.1) ω p.2 = v (l+p.1) ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box (l+h) univ, u p.1 ω p.2 = v p.1 ω p.2 := by
  have he : (box (l+h) univ).restrict {p : ℝ≥0 × ℝ | l < p.1}ᶜ = box l univ := by
    rw [box,Measure.restrict_restrict (measurableSet_lt measurable_const measurable_fst).compl,box]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_compl_iff,mem_ofPred_eq,not_lt,mem_prod,mem_Ioc]
    exact ⟨fun e => ⟨⟨e.2.1.1,e.1⟩,e.2.2⟩,fun e => ⟨e.1.2,⟨e.1.1,e.1.2.trans le_self_add⟩,e.2⟩⟩
  have hh : MeasurableSet {p : ℝ≥0 × ℝ | l < p.1} := measurableSet_lt measurable_const measurable_fst
  filter_upwards [ha,hb] with ω f g
  rw [← Measure.restrict_add_restrict_compl (μ := box (l+h) univ) hh,he,← translate_box,
    ae_add_measure_iff,(shiftBox_embed l).ae_map_iff]
  exact ⟨g,f⟩

omit [IsProbabilityMeasure P] in
theorem on_plan (plan : Plan G r T) (e : X 0 =ᵐ[P] Y 0)
    (next : ∀ z ∈ r, X z.cut =ᵐ[P] Y z.cut →
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, u (z.cut+p.1) ω p.2 = v (z.cut+p.1) ω p.2) ∧
      ∀ s, 0 < s → s ≤ z.length → X (z.cut+s) =ᵐ[P] Y (z.cut+s)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s := by
  induction plan with
  | start =>
    refine ⟨by simp [zero_box],fun s hs => ?_⟩
    rwa [show s = 0 from le_bot_iff.mp hs]
  | @next r z plan _ _ ih =>
    obtain ⟨g,h⟩ := ih (fun j hj => next j (List.mem_cons_of_mem _ hj))
    obtain ⟨f,k⟩ := next z List.mem_cons_self (h _ le_rfl)
    refine ⟨boxes_join g f,?_⟩
    intro t ht
    rcases le_or_gt t z.cut with old|now
    · exact h _ old
    obtain ⟨s,rfl⟩ := exists_add_of_le now.le
    exact k s (by simpa using now) (le_of_add_le_add_left ht)

variable {A : SegmentLaw Ω} {B C : GlobalLaw Ω} {w w' : Field Ω} {Z Z' : State Ω}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem scheduled_unique (plan : Plan G r T)
    (g : Scheduled F P G r T A B u w ξ X Z) (f : Scheduled F P G r T A C v w' ν Y Z')
    (e : ξ =ᵐ[P] ν)
    (one : ∀ z ∈ r, ∀ x y b d H K, x =ᵐ[P] y → A z x b H → A z y d K →
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, b p.1 ω p.2 = d p.1 ω p.2) ∧
        ∀ s ≤ z.length, H s =ᵐ[P] K s) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s := by
  apply on_plan plan (by rwa [g.starts,f.starts])
  intro z hz h
  obtain ⟨b,H,ha,_,hs,hb⟩ := g.sections z hz
  obtain ⟨d,K,hc,_,ht,hd⟩ := f.sections z hz
  obtain ⟨h1,h2⟩ := one z hz _ _ _ _ _ _ h ha hc
  constructor
  · filter_upwards [h1] with ω hw
    filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p he hp
    rw [← hb p.1 hp.1.1 hp.1.2,← hd p.1 hp.1.1 hp.1.2]
    exact he
  intro s hp he
  rw [← hs s hp he,← ht s hp he]
  exact h2 s he

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.scheduled_unique
