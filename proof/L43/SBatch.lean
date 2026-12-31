import L43.BothBatch

/-! The same-time stable update for two possibly different sources and
starts, in the filtration at the absolute time. The right field is the
specified free evolution and is identified by physical uniqueness. -/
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


include hu hb in
theorem stable_batch (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hν : Measurable[F 0] ν) (hi : under P ξ ν)
    (ha : InGraph P T I G) (ho : OrderedImpulses P T I J)
    (hy : StableEvolution D none T c v ν (.inserted .empty J) Y)
    (g : Scheduled F P G r T (tableLaw D c I) (withLoad D c (tableLoad I))
      u v (openingMass ξ I) X Y)
    (h : ∀ z ∈ r, IdentityPair z.domain z.length)
    (hs : s ≤ T) : BeforeBoth P I J s (X s) (Y s) := by
  refine batch_recover plan hx hν hi g (free_opening D hy) ?_ hs
  intro z hz fit w Z hw b _ hb'
  let N := FiniteTable.window z.cut z.length I
  let M := FiniteTable.window z.cut z.length J
  let E := Shift.prm D z.cut
  let cut := isStoppingTime_const (restart F z.cut) b
  have ht := plan.le hz
  have le : z.cut ≤ T := le_self_add.trans ht
  have p : PredictableField (restart F z.cut) (rel z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have bd := later_bound (l := z.cut) (h := z.length) ht hbound
  have H := start_known (hy.1 z.cut)
  have sup := FiniteTable.supported (l := z.cut) (h := z.length) (inside_stage ha ht fit)
  obtain ⟨w₀,v₀,A,B,ha',hb'',ord⟩ := ordered_tables E hu hb
    (strictPastInserts N cut) (strictPastInserts M cut) z.domain p hL bd
    (start_known (g.adapted z.cut)) H (strict_past_support N cut sup) (g.measures _ le)
    (strict_past_order cut (FiniteTable.ordered ht ho)) (h z hz)
  obtain ⟨d,Y',hd⟩ := free_evolution_of_prior E hu hb M p hL bd H
    (positive_of_pair E hu hb (h z hz) H M)
  obtain ⟨hf,hr⟩ := table_restart D hu hb J (l := z.cut) (h := z.length) ht pc hL hbound hy
  have e := (hd.2.2.2.2.2 _ le_rfl (rel z.cut v)
    ⟨hf.1,hf.2.1,hf.2.2 _ le_rfl⟩).2 b hb' _ (hr b hb')
  have h1 := stable_post_insert E hb' (A := some z.domain) N sup hw ha'
  have h2 := stable_post_insert E hb' (A := none) M
    (ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ) hd hb''
  exact ⟨A b,B b,ha'.1 b,hb''.1 b,(ord b hb').mono fun _ hx => hx.1,
    h1.2,e.symm.trans h2.2⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.stable_batch
