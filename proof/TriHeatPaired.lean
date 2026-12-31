import TriHeatFullLaw

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {φ : ℕ → ℕ}
variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [PolishSpace Ξ] [BorelSpace Ξ]
    {X : Ω → Ξ} {Y : Sample Q → Ξ}

theorem white_paired {W D : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ Z u)
    (pair : whitePair W D) (q : Approx (.white D) (whiteParam s) ν u V) :
    Conclusion P ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q)
        (W' D' : WhiteNoise (prob Q) (history Q F)), WhiteLimit W D γ μ Z u V Q φ W' D' ∧
          FullLaw P u V φ Q (fun ω => (whiteRead W ω,whiteRead D ω))
            (fun z => (whiteRead W' z,whiteRead D' z)) := by
  have sl := white_lower s
  obtain ⟨φ,Q,hQ,j,r⟩ := extract_full sl q ((whiteRead_meas W).prodMk (whiteRead_meas D))
    (R:=fun e : WhiteData × WhiteData => (e.1.1,e.2.1))
    (continuous_fst.fst.prodMk continuous_snd.fst)
  obtain ⟨W',D',hw,hd,pair'⟩ := j.white_lift sl q pair
  refine ⟨tight_from_lower sl q,φ,Q,hQ,W',D',⟨j,hw,hd,pair',
    retained_white (retain F j.old_law) hw s,white_record_pull j.old_law hw,
    white_record_pull j.old_law hd,j.observation sl q continuous_snd.snd⟩,r.replace ?_⟩
  exact Filter.EventuallyEq.of_eq
    (funext fun z => Prod.ext (congrFun (white_read_copy hw) z)
      (congrFun (white_read_copy hd) z))

set_option synthInstance.maxSize 512 in
theorem marked_paired {δ : Stable.Index} {W D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution W γ μ Z u)
    (pair : markedPair W D) (q : Approx (.marked D) (markedParam s) ν u V) :
    Conclusion P ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q)
        (W' D' : MarkedPRM δ (prob Q) (history Q F)), MarkedLimit W D γ μ Z u V Q φ W' D' ∧
          FullLaw P u V φ Q (fun ω => (markedRead W ω,markedRead D ω))
            (fun z => (markedRead W' z,markedRead D' z)) := by
  have sl := marked_lower s
  obtain ⟨φ,Q,hQ,j,r⟩ := extract_full sl q ((markedRead_meas W).prodMk (markedRead_meas D))
    (R:=fun e : MarkData × MarkData => (e.1.1,e.2.1))
    (continuous_fst.fst.prodMk continuous_snd.fst)
  obtain ⟨W',D',hw,hd,cw,cd,pair'⟩ := j.marked_lift sl q pair
  refine ⟨tight_from_lower sl q,φ,Q,hQ,W',D',⟨j,hw,hd,cw,cd,pair',
    retained_marked (retain F j.old_law) hw s,stable_record_pull j.old_law hw,
    stable_record_pull j.old_law hd,j.observation sl q continuous_snd.snd⟩,r.replace ?_⟩
  have keep := retain F j.old_law
  filter_upwards [marked_read_copy keep hw cw,marked_read_copy keep hd cd] with z hz ez
  exact Prod.ext hz ez


end SHEUnified.TriHeat
end
