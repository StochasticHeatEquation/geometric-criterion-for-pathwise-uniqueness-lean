import DS5RawCountLaw

/-! To check the limit on a realized common probability space, it is
enough to settle each original PRM count separately and the scalar
terminal mass. Each approximating pair carries its joint law. -/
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
variable {j : Stable.Index} {F₀ : Filtration ℝ≥0 mΔ} {N₀ : MarkedPRM j Q F₀}

theorem mass_of_count_limits (N : ∀ i, PoissonAt j (Z i))
    {U : ℕ → Δ → ℝ} {K₀ : ℕ → Δ → Measure Point}
    (hx : ∀ i, letI := (Z i).m; Measurable (massTwo (Xₙ i)))
    (hu : ∀ i, Measurable (U i)) (hm : ∀ i, Measurable (K₀ i))
    (law : ∀ i, letI := (Z i).m; letI := (Z i).pr;
      (Z i).P.map (fun x => (massTwo (Xₙ i) x,(N i).N x)) =
        Q.map (fun x => (U i x,K₀ i x)))
    (term : ∀ᵐ x ∂Q, Tendsto (fun i => U i x) atTop (𝓝 (massTwo Y₀ x)))
    (noise : ∀ k : JumpIndex, ∀ᵐ x ∂Q,
       Tendsto (fun i => (K₀ i x (jumpCell j k).carrier).toReal) atTop
         (𝓝 (N₀.N x (jumpCell j k).carrier).toReal)) :
    MassLimit Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i))
      Q Y₀ (jumpCode N₀) := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  refine mass_of_copies (R := fun i x => (U i x,readCounts j (K₀ i x)))
    (fun i => (hx i).prodMk (measurable_jumpCode (N i)))
    (fun i => (hu i).prodMk ((read_meas j).comp (hm i)))
    (fun i => copied_counts (N i) (hx i) (hu i) (hm i) (law i)) ?_
  filter_upwards [term,ae_all_iff.mpr noise,original_counts N₀] with x ht hs h0
  have hc : Tendsto (fun i => readCounts j (K₀ i x)) atTop (𝓝 (jumpCode N₀ x)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    rw [← congrFun h0 k]
    exact hs k
  exact ht.prodMk_nhds hc

theorem mass_of_raw (N : ∀ i, PoissonAt j (Z i))
    {U : ℕ → Δ → ℝ} {K₀ : ℕ → Δ → Measure Point}
    (hx : ∀ i, letI := (Z i).m; Measurable (massTwo (Xₙ i)))
    (hu : ∀ i, Measurable (U i)) (hm : ∀ i, Measurable (K₀ i))
    (law : ∀ i, letI := (Z i).m; letI := (Z i).pr;
      (Z i).P.map (fun x => (massTwo (Xₙ i) x,(N i).N x)) =
        Q.map (fun x => (U i x,K₀ i x)))
    (term : ∀ᵐ x ∂Q, Tendsto (fun i => U i x) atTop (𝓝 (massTwo Y₀ x)))
    (noise : ∀ k : JumpIndex, ∀ᵐ x ∂Q, ∀ᶠ i in atTop,
       K₀ i x (jumpCell j k).carrier = N₀.N x (jumpCell j k).carrier) :
    MassLimit Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i))
      Q Y₀ (jumpCode N₀) := by
  refine mass_of_count_limits N hx hu hm law term ?_
  intro k
  filter_upwards [noise k] with x h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  exact congrArg ENNReal.toReal hi.symm

#print axioms mass_of_count_limits
#print axioms mass_of_raw
end DS5.Grid
