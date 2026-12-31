import TriHeatObserve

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

open Unified.Stable
open scoped Range
variable {φ : ℕ → ℕ}

theorem whiteParam {W : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ Z u) :
    RootAux.Admissible 2 γ :=
  ⟨by norm_num,le_rfl,s.admissible.1,s.admissible.2⟩

theorem markedParam {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) : RootAux.Admissible δ.val γ :=
  ⟨δ.property.1,δ.property.2.le,s.admissible.1,s.admissible.2⟩

/-- The original and auxiliary white noise, including their full rectangle values,
are pulled back from the prelimit space. Both observed arrays and the lower solution
are kept in the same joint law. -/
structure WhiteLimit (W D : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) (V : ℕ → Paths.Field Ω)
    (Q : Measure (Ω × Space)) [IsProbabilityMeasure Q] (φ : ℕ → ℕ)
    (W' D' : WhiteNoise (prob Q) (history Q F)) : Prop where
  joint : Joint P u V (Limit.white W) (Limit.white D) Q φ
  first : ∀ C, W'.value C = W.value C ∘ old Q
  second : ∀ C, D'.value C = D.value C ∘ old Q
  pair : whitePair W' D'
  lower : Gaussian.WeakSolution W' γ μ (Inclusion.process (old Q) Z) (Inclusion.field (old Q) u)
  record₁ : WhiteRecord W' address (getFirst ∘ afterLaw Q u (Limit.white W) (Limit.white D))
  record₂ : WhiteRecord D' address (getSecond ∘ afterLaw Q u (Limit.white W) (Limit.white D))
  obs : Observation P F (prob Q) (history Q F)
    (beforeLaw u V (Limit.white W) (Limit.white D) ∘ φ)
    (afterLaw Q u (Limit.white W) (Limit.white D)) Prod.fst (increasing φ) getSecond
    (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q)

/-- The marked branch retains the entire random measures, including every mark
outside any finite cutoff used to build an approximation. -/
structure MarkedLimit {δ : Stable.Index} (W D : MarkedPRM δ P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) (V : ℕ → Paths.Field Ω)
    (Q : Measure (Ω × Space)) [IsProbabilityMeasure Q] (φ : ℕ → ℕ)
    (W' D' : MarkedPRM δ (prob Q) (history Q F)) : Prop where
  joint : Joint P u V (Limit.stable W) (Limit.stable D) Q φ
  first : W'.N = W.N ∘ old Q
  second : D'.N = D.N ∘ old Q
  count₁ : ∀ C, W'.count C = W.count C ∘ old Q
  count₂ : ∀ C, D'.count C = D.count C ∘ old Q
  pair : markedPair W' D'
  lower : Stable.LocalWeakSolution W' γ μ (Inclusion.process (old Q) Z) (Inclusion.field (old Q) u)
  record₁ : StableRecord W' address (getFirst ∘ afterLaw Q u (Limit.stable W) (Limit.stable D))
  record₂ : StableRecord D' address (getSecond ∘ afterLaw Q u (Limit.stable W) (Limit.stable D))
  obs : Observation P F (prob Q) (history Q F)
    (beforeLaw u V (Limit.stable W) (Limit.stable D) ∘ φ)
    (afterLaw Q u (Limit.stable W) (Limit.stable D)) Prod.fst (increasing φ) getSecond
    (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q)

theorem white_joint {W D : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ Z u)
    (pair : whitePair W D) (q : Approx (.white D) (whiteParam s) ν u V) :
    Conclusion P ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q)
        (W' D' : WhiteNoise (prob Q) (history Q F)), WhiteLimit W D γ μ Z u V Q φ W' D' := by
  have sl := white_lower s
  obtain ⟨φ,Q,hQ,j⟩ := extract sl q (white_meas W) (white_meas D)
  obtain ⟨W',D',hw,hd,pair'⟩ := j.white_lift sl q pair
  exact ⟨tight_from_lower sl q,φ,Q,hQ,W',D',j,hw,hd,pair',
    retained_white (retain F j.old_law) hw s,white_record_pull j.old_law hw,
    white_record_pull j.old_law hd,j.observation sl q continuous_snd.snd⟩

theorem marked_joint {δ : Stable.Index} {W D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution W γ μ Z u)
    (pair : markedPair W D) (q : Approx (.marked D) (markedParam s) ν u V) :
    Conclusion P ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q)
        (W' D' : MarkedPRM δ (prob Q) (history Q F)), MarkedLimit W D γ μ Z u V Q φ W' D' := by
  have sl := marked_lower s
  obtain ⟨φ,Q,hQ,j⟩ := extract sl q (stable_meas W) (stable_meas D)
  obtain ⟨W',D',hw,hd,cw,cd,pair'⟩ := j.marked_lift sl q pair
  exact ⟨tight_from_lower sl q,φ,Q,hQ,W',D',j,hw,hd,cw,cd,pair',
    retained_marked (retain F j.old_law) hw s,stable_record_pull j.old_law hw,
    stable_record_pull j.old_law hd,j.observation sl q continuous_snd.snd⟩

end SHEUnified.TriHeat
end
