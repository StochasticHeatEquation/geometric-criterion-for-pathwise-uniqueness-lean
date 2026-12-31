import DirectSign

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

theorem cap_restart (hK : 0 < K)
    (hy : After M N (fun _ => 0) (T+T) K x Y)
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0))) (ht : ∀ ω, r ω ≤ T) :
    After M N r T K (fun ω => Y ω (r ω)) Y := by
  refine ⟨hy.adapted,hy.paths,fun _ => rfl,hy.pred,?_⟩
  have hreg : Unified.Theory11.Regular F (fun ω => Y ω 0) Y :=
    ⟨hy.adapted,hy.paths,fun _ => rfl⟩
  intro i
  obtain ⟨J,hj,_,_,he⟩ := hy.equation i
  obtain ⟨A,ha,had,hc⟩ := future_exists hr N M T hK i hreg
  refine ⟨A,ha,had,hc,?_⟩
  filter_upwards [he,increment_agree ha hj] with ω e eq u hu
  have hl : u ≤ 0 + (T+T) := by
    rw [zero_add]
    exact hu.2.trans (add_le_add (ht ω) le_rfl)
  have h₀ := e (r ω) ⟨bot_le,hu.1.trans hl⟩
  have h₁ := e u ⟨bot_le,hl⟩
  have heq := eq (r ω) u hu.1 (fun p hp => by
    have h₀' : p.1 ∈ Ioc (0:ℝ≥0) (0 + (T+T)) := ⟨bot_le.trans_lt hp.1,hp.2.trans hl⟩
    have h₁' : p.1 ∈ Ioc (r ω) (r ω + T) := ⟨hp.1,hp.2.trans hu.2⟩
    simp only [futureField,noise,h₀',h₁',true_and])
  have hi := h₁.1.mono_set (Ioc_subset_Ioc (show (0:ℝ≥0) ≤ r ω from bot_le) le_rfl)
  have hu' := setIntegral_union (f := fun v => drift M (compensation α K) (Y ω v) i)
    (μ := Unified.Theory11.clock) (Ioc_disjoint_Ioc_of_le (le_refl (r ω))) measurableSet_Ioc h₀.1 hi
  rw [Ioc_union_Ioc_eq_Ioc (show (0:ℝ≥0) ≤ r ω from bot_le) hu.1] at hu'
  refine ⟨hi,?_⟩
  linarith only [h₀.2,h₁.2,heq,hu']

def CoversActive (M : Model I) (S : Strip) (T : ℝ≥0) :=
  (Ioc (0:ℝ≥0) T ⊆ S.T) ∧
    ∀ i : I, M.e i ≠ 0 → Ico (Unified.Theory11.cell M i) (Unified.Theory11.cell M i + M.l) ⊆ S.B

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem clear_action (N : MarkedPRM α P F) (hS : CoversActive M S T) (k : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ clearMarks N S k → ∀ p : Stable.Point, p.1 ∈ Ioc 0 T →
      N.N ω {p} = 1 → ∀ y : State I, raiseAt M ((k:ℝ)+1) p y = y := by
  let L := largeWindow α S.mT S.mB S.fT S.fB k
  filter_upwards [N.version L] with ω hv hc p hp hn y
  change N.count L ω = 0 at hc
  rw [hc,Nat.cast_zero] at hv
  funext i
  by_cases he : M.e i = 0
  · simp [raiseAt,he]
  have nh : ¬Unified.Theory11.large M ((k:ℝ)+1) i p := by
    intro h
    have hm : p ∈ L.carrier := ⟨hS.1 hp,hS.2 i he h.1,h.2⟩
    have hb := measure_mono (μ := N.N ω) (singleton_subset_iff.mpr hm)
    rw [hv,hn] at hb
    exact one_ne_zero (le_bot_iff.mp hb)
  simp [raiseAt,nh]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.cap_restart
#print axioms Unified.Theory12.DC30.cap_restart
#check Unified.Theory12.DC30.clear_action
#print axioms Unified.Theory12.DC30.clear_action
