import DS5MassLimit

/-! Common-space recovery of the required joint weak limit. The copied
    samples must have the entire paired law at each index. No joint
    coupling of maps out of the original sample spaces is postulated. -/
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
  {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}


theorem mass_of_copies {R : ℕ → Δ → ℝ × (I → ℝ)}
    (hm : ∀ i, letI := (Z i).m; Measurable (fun x => (massTwo (Xₙ i) x,G i x)))
    (hr : ∀ i, Measurable (R i))
    (law : ∀ i, letI := (Z i).m;
      (Z i).P.map (fun x => (massTwo (Xₙ i) x,G i x)) = Q.map (R i))
    (conv : ∀ᵐ x ∂Q, Tendsto (fun i => R i x) atTop (𝓝 (massTwo Y₀ x,J x))) :
    MassLimit Z Xₙ G Q Y₀ J := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  intro f
  have eq (i : ℕ) : (∫ x, f (massTwo (Xₙ i) x,G i x) ∂(Z i).P) =
      ∫ x, f (R i x) ∂Q := by
    rw [← integral_map (hm i).aemeasurable f.continuous.aestronglyMeasurable,law i,
      integral_map (hr i).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun i => (f.continuous.measurable.comp (hr i)).aestronglyMeasurable)
    (integrable_const _) (fun i => ae_of_all _ fun x => f.norm_coe_le_norm (R i x)) ?_
  exact conv.mono fun x hx => (f.continuous.tendsto _).comp hx

#print axioms mass_of_copies
end DS5.Grid
