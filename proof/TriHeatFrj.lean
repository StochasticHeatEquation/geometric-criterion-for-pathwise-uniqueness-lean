import TriHeatFrozen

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
    {f₀ : Paths.Field (Twice P)} {V₀ : ℕ → Paths.Field (Twice P)}
    {A B : Twice P → ArrayR} {φ : ℕ → ℕ}

abbrev jointF (Q : Measure (Twice P × Space)) (F : Filtration ℝ≥0 m) :=
  history Q (productF P F)
abbrev wideF (Q : Measure (Twice P × Space)) (F : Filtration ℝ≥0 m) :=
  history Q (frozenF P F)

def lowerSide (P : Measure Ω) (Q : Measure (Twice P × Space)) :=
  Triangle.first P ∘ old Q

def upperSide (P : Measure Ω) (Q : Measure (Twice P × Space)) :=
  Triangle.second P ∘ old Q

def lowerF (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure (Twice P × Space)) :=
  Filtration.const ℝ≥0 (m.comap (lowerSide P Q))
    (((first_law P).measurable.comp (meas_old Q)).comap_le)

theorem common_le_wide (Q : Measure (Twice P × Space)) (F : Filtration ℝ≥0 m) :
    jointF Q F ≤ wideF Q F := history_mono (product_le_frozen P F)

theorem lower_le_wide_zero (Q : Measure (Twice P × Space)) (F : Filtration ℝ≥0 m)
    (t : ℝ≥0) : lowerF P Q t ≤ wideF Q F 0 := by
  change m.comap (Triangle.first P ∘ old Q) ≤ _
  rw [← MeasurableSpace.comap_comp]
  have hl : m.comap (Triangle.first P) ≤ frozenF P F 0 :=
    le_trans le_sup_left (le_usual (P:=twice P) (frozenBase P F) 0)
  exact le_trans (MeasurableSpace.comap_mono hl)
    (le_trans le_sup_left (le_usual (P:=prob Q) (rawPast Q (frozenF P F)) 0))

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem keep_lower (j : Joint (twice P) f₀ V₀ A B Q₀ φ) (F : Filtration ℝ≥0 m) :
    Inclusion.Retains P F (prob Q₀) (lowerF P Q₀) (lowerSide P Q₀) :=
  ⟨(first_law P).comp (retain (productF P F) j.old_law).law,
    fun t => MeasurableSpace.comap_mono (F.le t)⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem keep_upper (j : Joint (twice P) f₀ V₀ A B Q₀ φ) (F : Filtration ℝ≥0 m) :
    Inclusion.Retains P F (prob Q₀) (wideF Q₀ F) (upperSide P Q₀) := by
  refine ⟨(second_law P).comp (retain (frozenF P F) j.old_law).law,fun t => ?_⟩
  rw [upperSide,← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono
    (((second_retains P F).past t).trans (product_le_frozen P F t))).trans
    ((retain (frozenF P F) j.old_law).past t)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Joint.frozen_indep (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    {H : ℝ≥0 → MeasurableSpace Ω} (h : OpenFuture P H)
    (hi : ∀ t, Indep (F t) (H t) P) (t : ℝ≥0) :
    Indep (wideF Q₀ F t) ((H t).comap (upperSide P Q₀)) (prob Q₀) := by
  rw [upperSide,← MeasurableSpace.comap_comp]
  exact future (F:=frozenF P F) j.old_law j.relative
    (fun i r => (hx i r).trans (product_le_frozen P F r))
    (h.lift (second_law P)) (frozen_future h hi) t

theorem Joint.white_frozen (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t) (W : WhiteNoise P F) :
    ∃ B' : WhiteNoise (prob Q₀) (wideF Q₀ F), ∀ C, B'.value C = W.value C ∘ upperSide P Q₀ :=
  ⟨projectWhite W (keep_upper j F).law (keep_upper j F).past
    (j.frozen_indep hx (future_white W) W.future),fun _ => rfl⟩

theorem Joint.marked_frozen (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    {δ : Stable.Index} (D : MarkedPRM δ P F) :
    ∃ B' : MarkedPRM δ (prob Q₀) (wideF Q₀ F), B'.N = D.N ∘ upperSide P Q₀ ∧
      ∀ C, B'.count C = D.count C ∘ upperSide P Q₀ := by
  refine ⟨pull_driver D (keep_upper j F).law (keep_upper j F).past ?_,rfl,fun _ => rfl⟩
  intro t
  rw [counts_comap]
  exact j.frozen_indep hx (future_marked D) D.future t

end SHEUnified.TriHeat
end
