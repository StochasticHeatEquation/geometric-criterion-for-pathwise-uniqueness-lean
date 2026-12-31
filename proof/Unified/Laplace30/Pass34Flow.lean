import Unified.Laplace30.Pass34Whole

/-! Consume just the original weak joint convergence, on singleton lists.
No stochastic rate, terminal comparison, strong readout or coupling
assumption enters the implication from lattice pass to Laplace order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}

open Theory12 (observe probe continuous_cell)
open Local16 (SchemePath)
attribute [local instance] Theory15.stateBorel Local16.Strong.Stamp.state_polish
variable {U : State → Paths.Process Ω} {T : ℝ≥0}

theorem from_weak_limit (g : ActualGrids Y d b a) (ht : 0 < T)
    (h : ∀ μ : State, JointLimit P (fun (_ : Unit) k => path Y k (start k μ)) T
      (fun _ => U μ)) : GridPass P U T Y := by
  let : MetricSpace (Unit → State) := TopologicalSpace.metrizableSpaceMetric (Unit → State)
  have e := g.evolution ht
  apply e.pass
  intro μ j
  have hu : TendstoInMeasure P (fun n ω (_ : Unit) => terminal Y T μ n ω)
      atTop (fun ω _ => U μ T ω) := h μ
  have ho : Continuous (observe (probe j)) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (probe j)
  have hm (n) : AEStronglyMeasurable
      (fun ω => observe (probe j) (terminal Y T μ n ω)) P := by
    have hv : Measurable (fun ω => vector n (Y n (start n μ) T ω)) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
        (((e n).law _ (start_nonneg n μ)).obs T ⟨T.coe_nonneg,le_rfl⟩)
    exact ((ho.comp (continuous_cell (Nat.succ_pos (n+1)))).comp_stronglyMeasurable
      hv.stronglyMeasurable).aestronglyMeasurable
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨r,hr,he⟩ := (hu.comp hs).exists_seq_tendsto_ae
  refine ⟨r,?_⟩
  exact tendstoInMeasure_of_tendsto_ae (g := fun ω => observe (probe j) (U μ T ω))
    (fun n => hm (s (r n))) (he.mono fun ω hw =>
      (ho.tendsto _).comp (tendsto_pi_nhds.mp hw ())) ε hε

theorem LatticePass.bootstrap (h : LatticePass.{u,0} d b a) (p : Physical d b γ U) :
    ∃ Y, ActualGrids Y d b a ∧ ∀ T : ℝ≥0, 0 < T → GridPass P U T Y := by
  obtain ⟨_,Y,V,g,v,c⟩ := h
  refine ⟨Y,g,?_⟩
  intro T ht
  refine GridPass.versions (d := d) (b := b) (from_weak_limit g ht ?_) v p
  intro μ
  obtain ⟨q,z,w⟩ := c (fun _ : Unit => μ)
  exact (w _ q).2 _ z T ht

theorem correlation (g : ActualGrids Y d b a) (ht : 0 < T) (z : GridPass P U T Y)
    (μ ν : State) : ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  cases d with
  | white W => exact AllWhite.continuous g a ht z.probes μ ν
  | marked N => exact MarkedGrids.continuous g ht z.probes (marked_sign N b a T) μ ν

def OrderAt (d : Driver P F α) (b : Fixed α) (γ : ℝ)
    (U : State → Paths.Process Ω) (T : ℝ≥0) : Prop :=
  (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
    UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
    StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
  ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
    SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
    BorelCorrelation P T ν X Y

theorem laplace_order_of_pass (h : LatticePass.{u,0} d b a) (p : Physical d b γ U)
    (ht : 0 < T) : OrderAt d b γ U T := by
  obtain ⟨Y,g,k⟩ := h.bootstrap p
  have z := k T ht
  have c := correlation g ht z
  refine ⟨(laplace_order_proof a ht p z
    ((g.evolution ht).compare a ht (all_dual b a T)) c).1,?_⟩
  intro μ ν X Z x y hx hy
  exact ordinary_order a hx hy ht (p.versions hx hy (c μ ν))

theorem laplace_order_of_line (p : Physical d b γ U) (ht : 0 < T)
    (line : LineWitness T d b a) : OrderAt d b γ U T :=
  physical_order p ht (make_realization ht line)

end Unified.Laplace30.DualOrder.Pass
