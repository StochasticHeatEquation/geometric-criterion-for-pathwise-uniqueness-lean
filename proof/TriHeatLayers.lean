import TriHeatFrj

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

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem retain_increase {J : Filtration ℝ≥0 m} (hl : F ≤ J) :
    Inclusion.Retains P F P J id :=
  ⟨MeasurePreserving.id P,fun t => by rw [MeasurableSpace.comap_id]; exact hl t⟩

/-- The three filtrations of the frozen-background construction, with the
increment clock at all finite horizons on the actual joint limit. -/
structure Layers (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (a γ : ℝ) (μ : FiniteMeasure ℝ) (Z : Paths.Process Ω) (u : Paths.Field Ω)
    (Q : Measure (Twice P × Space)) [IsProbabilityMeasure Q] : Prop where
  common : jointF Q F ≤ wideF Q F
  held : ∀ t, lowerF P Q t ≤ wideF Q F 0
  lower : Paths.WeakData (prob Q) (lowerF P Q) a μ
    (Inclusion.process (lowerSide P Q) Z) (Inclusion.field (lowerSide P Q) u)
  predict : Paths.PredictableField (jointF Q F).predictable (difference Q)
  control : Inputs (prob Q) (wideF Q F) a 1
    (Triangle.source a γ (Inclusion.field (lowerSide P Q) u) (difference Q))
  clock : ∀ᵐ ω ∂prob Q, ∀ T, (∫⁻ z, Clock.power
    (Triangle.source a γ (Inclusion.field (lowerSide P Q) u) (difference Q)) a ω z
      ∂Clock.spaceTime T) < ∞

variable {X Y : Twice P → ArrayR}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem layers (h : RootAux.Admissible a γ) (hd : Paths.WeakData P F a μ Z u)
    (j : Joint (twice P) (Inclusion.field (Triangle.first P) u) V₀ X Y Q₀ φ)
    (r : Realizes (prob Q₀) (jointF Q₀ F)
      (Prod.fst ∘ afterLaw Q₀ (Inclusion.field (Triangle.first P) u) X Y)
      (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) :
    Layers P F a γ μ Z u Q₀ := by
  have hi : Inputs (prob Q₀) (jointF Q₀ F) a 1
      (Triangle.source a γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) :=
    (constants h).final_inputs r
  have hp := (retain_increase (P:=prob Q₀) (common_le_wide Q₀ F)).predField hi.predictable
  refine ⟨common_le_wide Q₀ F,lower_le_wide_zero Q₀ F,(keep_lower j F).weak hd,r.pv,
    ⟨hi.nonneg,hp,hi.finite⟩,?_⟩
  simpa only [mul_one] using hi.finite

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem wide_observation {u₀ : Paths.Field (Twice P)}
    (o : Observation (twice P) (productF P F) (prob Q₀) (jointF Q₀ F)
      (beforeLaw u₀ V₀ X Y ∘ φ) (afterLaw Q₀ u₀ X Y) Prod.fst (increasing φ) getSecond
      (fun _ => u₀) (V₀ ∘ φ) (Inclusion.field (old Q₀) u₀) (difference Q₀)) :
    Observation (twice P) (productF P F) (prob Q₀) (wideF Q₀ F)
      (beforeLaw u₀ V₀ X Y ∘ φ) (afterLaw Q₀ u₀ X Y) Prod.fst (increasing φ) getSecond
      (fun _ => u₀) (V₀ ∘ φ) (Inclusion.field (old Q₀) u₀) (difference Q₀) := by
  have r := retain_increase (P:=prob Q₀) (common_le_wide Q₀ F)
  exact ⟨o.paths,o.records,o.diverges,o.law,o.before,r.predField o.after.pu,
    r.predField o.after.pv,o.after.xu,o.after.xv⟩

theorem WhiteLimit.frozen {W : WhiteNoise P F}
    {A B : WhiteNoise (twice P) (productF P F)}
    {A' B' : WhiteNoise (prob Q₀) (jointF Q₀ F)}
    (l : WhiteLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Gaussian.WeakSolution W γ μ Z u)
    (sl : Gaussian.WeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : ∀ C, B.value C = W.value C ∘ Triangle.second P)
    (q : Approx (.white B) (whiteParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    Layers P F 2 γ μ Z u Q₀ ∧ ∃ D : WhiteNoise (prob Q₀) (wideF Q₀ F),
      (∀ C, D.value C = B'.value C) ∧ WhiteRecord D address (Limit.white B ∘ old Q₀) := by
  obtain ⟨D,hD⟩ := l.joint.white_frozen (l.joint.past (white_lower sl) q) W
  have he : ∀ C, D.value C = B'.value C := by
    intro C
    rw [hD,l.second,hb]
    rfl
  refine ⟨layers (whiteParam s) s.paths l.joint l.obs.after,D,he,?_⟩
  intro i c hc
  rw [he]
  exact l.record₂ i c hc

theorem MarkedLimit.frozen {δ : Stable.Index} {D : MarkedPRM δ P F}
    {A B : MarkedPRM δ (twice P) (productF P F)}
    {A' B' : MarkedPRM δ (prob Q₀) (jointF Q₀ F)}
    (l : MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (sl : Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : B.N = D.N ∘ Triangle.second P)
    (q : Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    Layers P F δ.val γ μ Z u Q₀ ∧ ∃ E : MarkedPRM δ (prob Q₀) (wideF Q₀ F),
      E.N = B'.N ∧ StableRecord E address (Limit.stable B ∘ old Q₀) := by
  obtain ⟨E,hE,_⟩ := l.joint.marked_frozen (l.joint.past (marked_lower sl) q) D
  have he : E.N = B'.N := by rw [hE,l.second,hb];rfl
  refine ⟨layers (markedParam s) s.paths l.joint l.obs.after,E,he,?_⟩
  intro i c hc
  obtain ⟨I,hI,hi⟩ := l.record₂ i c hc
  exact ⟨I,(retain_increase (P:=prob Q₀) (common_le_wide Q₀ F)).compensated
    (D:=B') (B:=E) he hI,hi⟩

end SHEUnified.TriHeat
end
