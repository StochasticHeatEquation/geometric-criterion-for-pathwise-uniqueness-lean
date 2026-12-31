import Unified.Local20.SingleLevel

/-! Fixed-upper-cut construction, local convergence and positivity for
pathwise finite data. All cutoffs share one driving PRM. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

include e in
theorem unstop [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (hm : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : Coefficient P B (view c))
    (hr : Supported P R (view c)) (pc : PredictableField F c)
    (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q) :
    ∃ H L, ∃ U : ℝ → ℝ≥0 → Ω → ℝ → ℝ, ∃ J : ℝ → ℝ≥0 → Ω → Conv.Space,
      Solution d D M (Ioc 0 M) c (Cap.data ξ q) H L ∧ Positive P (view H) ∧
      (∀ ε, 0 < ε → ε < M → Solution d D M (Ioc ε M) c (Cap.data ξ q) (U ε) (J ε) ∧
        Positive P (view (U ε))) ∧
      Covers P (level ξ q) ∧ (∀ n, IsStoppingTime F (level ξ q n)) ∧
      ∀ n, Tendsto (fun ε => energy P 0
        (stopField (level ξ q n) H - stopField (level ξ q n) (U ε))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨δ,_,hδ,η,hd⟩ := choose_discount a hm B R
  have r : Params P F a M B R c (Ioc 0 M) η δ :=
    ⟨hm,hB,hR,hb,hr,pc,measurableSet_Ioc,Subset.rfl,hd,hδ⟩
  have rs (ε : ℝ) (he : 0 < ε) : Params P F a M B R c (Ioc ε M) η δ :=
    narrow r measurableSet_Ioc (fun _ hz => ⟨he.trans hz.1,hz.2⟩)
  choose A X U J ha hf hp hu ht using fun n =>
    solve e d D hm hB hR hb hr pc (start_meas hξ n) (clip_data hq (is_stop hq n))
      (start_mem P hξ n) (clip_mem hq n)
  have hg := level_stop hξ hq
  have hc := covers ξ hq
  have hw := input_prefix η ξ hq
  obtain ⟨L,h,hpos⟩ := glue e r hg hc hw ha hf hp
  let V := fun ε => pasted (fun n => U n ε)
  have aux (ε : ℝ) : ∃ N, 0 < ε → ε < M →
      Solution d D M (Ioc ε M) c (Cap.data ξ q) (V ε) N ∧ Positive P (view (V ε)) := by
    by_cases hε : 0 < ε ∧ ε < M
    · obtain ⟨N,hn⟩ := glue e (rs ε hε.1) hg hc hw
        (fun n => (hu n ε hε.1 hε.2).1) (fun n => (hu n ε hε.1 hε.2).2.1)
        (fun n => (hu n ε hε.1 hε.2).2.2)
      exact ⟨N,fun _ _ => hn⟩
    · exact ⟨L,fun h1 h2 => (hε ⟨h1,h2⟩).elim⟩
  choose N hn using aux
  refine ⟨pasted A,L,V,N,h,hpos,hn,hc,hg,?_⟩
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht n)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_cut hm] with ε hε
  exact localized_le (pasted_agrees e r hg hc hw ha n) (pasted_agrees e (rs ε hε.1)
    hg hc hw (fun i => (hu i ε hε.1 hε.2).1) n)

end Unified.Local20.Single
