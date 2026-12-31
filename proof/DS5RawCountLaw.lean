import DS5MassCopies
import DS5DriverEdit

/-! Read the determining array directly from the actual random measure.
Only the version theorem is used, simultaneously over the countable
family of windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open scoped BoundedContinuousFunction
variable {I : Type*} [Countable I]
  {Δ : Type*} [mΔ : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}


open Unified.Couple Unified.Stable
variable {j : Stable.Index} {N₀ : MarkedPRM j P F}

def readCounts (j : Stable.Index) (m : Measure Point) (i : JumpIndex) : ℝ :=
  (m (jumpCell j i).carrier).toReal

theorem read_meas (j : Stable.Index) : Measurable (readCounts j) := by
  apply Measurable.of_eval
  intro i
  exact (Measure.measurable_coe (jumpCell j i).measurable).ennreal_toReal

theorem original_counts (N₀ : MarkedPRM j P F) :
    (fun x => readCounts j (N₀.N x)) =ᵐ[P] jumpCode N₀ := by
  filter_upwards [ae_all_iff.mpr fun i => N₀.version (jumpCell j i)] with x hw
  funext i
  change (N₀.N x (jumpCell j i).carrier).toReal = ((N₀.count (jumpCell j i) x):ℝ)
  rw [hw i]
  simp

theorem copied_counts (N₀ : MarkedPRM j P F)
    {V₀ : Ω → ℝ} {U : Δ → ℝ} {K₀ : Δ → Measure Point}
    (hv : Measurable V₀) (hu : Measurable U) (hk : Measurable K₀)
    (law : P.map (fun x => (V₀ x,N₀.N x)) = Q.map (fun x => (U x,K₀ x))) :
    P.map (fun x => (V₀ x,jumpCode N₀ x)) =
      Q.map (fun x => (U x,readCounts j (K₀ x))) := by
  have hm : Measurable N₀.N := Measure.measurable_of_measurable_coe N₀.N fun B hB => N₀.eval B hB
  let f := fun z : ℝ × Measure Point => (z.1,readCounts j z.2)
  have hf : Measurable f := measurable_fst.prodMk ((read_meas j).comp measurable_snd)
  have eq := congrArg (Measure.map f) law
  rw [Measure.map_map hf (hv.prodMk hm),Measure.map_map hf (hu.prodMk hk)] at eq
  refine Eq.trans (Measure.map_congr ?_) eq
  filter_upwards [original_counts N₀] with x h
  exact congrArg (fun y => (V₀ x,y)) h.symm

#print axioms readCounts
#print axioms read_meas
#print axioms original_counts
#print axioms copied_counts
end DS5.Grid
