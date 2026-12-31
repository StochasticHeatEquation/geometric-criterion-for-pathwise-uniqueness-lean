import Unified.Laplace30.OrderSites
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Weak passage for the actual forward state law. There is one cell law
for every finite start, independent of the choice of the Laplace test. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
attribute [local instance] Theory15.stateBorel
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Unified.Laplace30.DualOrder.Lattice (Profile cone)

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} {b : Fixed α} {T : ℝ≥0} {Y : GridFamily Ω}
    {U : State → Paths.Process Ω} {μ : State}

def lawGrid (P : Measure Ω) (Y : GridFamily Ω) (T : ℝ≥0)
    (k : ℕ) (x : Profile) := P.map (Y k x T)

omit [IsProbabilityMeasure P] in
theorem GridEvolution.meas (e : GridEvolution P b γ T Y)
    (k : ℕ) (x : Profile) (hx : x ∈ cone (domain k)) :
    Measurable (Y k x T) :=
  ((e k).law x hx).obs T ⟨T.coe_nonneg,le_rfl⟩

theorem GridEvolution.prob (e : GridEvolution P b γ T Y)
    (k : ℕ) (x : Profile) (hx : x ∈ cone (domain k)) :
    IsProbabilityMeasure (lawGrid P Y T k x) :=
  (Measure.isProbabilityMeasure_map_iff (e.meas k x hx).aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure P] in
theorem GridEvolution.pos (e : GridEvolution P b γ T Y)
    (k : ℕ) (x : Profile) (hx : x ∈ cone (domain k)) :
    ∀ᵐ z ∂lawGrid P Y T k x, z ∈ cone (domain k) := by
  have mc : MeasurableSet (cone (domain k)) := by
    simp only [cone,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_pi_apply i)
  exact (ae_map_iff (e.meas k x hx).aemeasurable mc).mpr
    (((e k).law x hx).positive T ⟨T.coe_nonneg,le_rfl⟩)

theorem GridPass.bounded_limit (h : GridPass P U T Y)
    (g : State →ᵇ ℝ) (μ : State) :
    Tendsto (fun k => ∫ ω, g (terminal Y T μ k ω) ∂P) atTop
      (𝓝 (∫ ω, g (U μ T ω) ∂P)) := by
  let M : ℕ → Ω → Unit → State := fun k ω _ => terminal Y T μ k ω
  let N : Ω → Unit → State := fun ω _ => U μ T ω
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨r,_,hr⟩ := Theory12.joint_weak_subseq (P:=P) (M:=M) (N:=N)
    (fun _ j => h.probes μ j) (s ∘ φ) hφ
  refine ⟨φ ∘ r,?_⟩
  have me (k : ℕ) : Measurable (fun ω => g (terminal Y T μ k ω)) :=
    (g.continuous.comp (Theory12.continuous_cell (Nat.succ_pos (k+1)))).measurable.comp
      (h.measurable μ k)
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖g‖)
    (fun n => (me (s (φ (r n)))).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _
  · filter_upwards [hr] with ω hw
    exact (g.continuous.tendsto _).comp (tendsto_pi_nhds.mp hw ())

theorem GridPass.weak (h : GridPass P U T Y)
    (hm : Measurable (U μ T)) (S : ℕ → ProbabilityMeasure State)
    (hs : ∀ k, (S k : Measure State) = P.map (terminal Y T μ k))
    (ip : IsProbabilityMeasure (P.map (U μ T))) :
    Tendsto S atTop (𝓝 (⟨P.map (U μ T),ip⟩ : ProbabilityMeasure State)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have H (k) : Measurable (terminal Y T μ k) :=
    (Theory12.continuous_cell (Nat.succ_pos (k+1))).measurable.comp (h.measurable μ k)
  have eq (k) : (∫ η, g η ∂(S k : Measure State)) =
      ∫ ω, g (terminal Y T μ k ω) ∂P := by
    rw [hs,integral_map (H k).aemeasurable g.continuous.measurable.aestronglyMeasurable]
  simp_rw [eq]
  change Tendsto _ _ (𝓝 (∫ η, g η ∂P.map (U μ T)))
  rw [integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact h.bounded_limit g μ

def LawPrice (R : Profile → Measure Profile) (D : Finset ℤ) (l : ℝ) (f x : Profile) :=
  ∫ u, Real.exp (-l * ∑ i ∈ D, u i * f i) ∂R x

omit [IsProbabilityMeasure P] in
theorem GridEvolution.price_eq (e : GridEvolution P b γ T Y)
    (k : ℕ) (f x : Profile) (hx : x ∈ cone (domain k)) :
    LawPrice (lawGrid P Y T k) (domain k) (mesh k) f x =
      Lattice.forward P (domain k) (mesh k) T (Y k) f x := by
  have c : Continuous (fun u : Profile =>
      Real.exp (-mesh k * ∑ i ∈ domain k, u i * f i)) := by fun_prop
  rw [LawPrice,lawGrid,integral_map (e.meas k x hx).aemeasurable
    c.measurable.aestronglyMeasurable]
  simp only [Lattice.forward,Theory13.laplace,neg_mul]

theorem GridEvolution.all_prices (e : GridEvolution P b γ T Y)
    (a : Admissible α γ) (ht : 0 < T) (dual : DualSystems b a T)
    (k : ℕ) (f : SHEUnified.R3.Start (domain k))
    (x y : Profile) (hx : x ∈ cone (domain k)) (hy : y ∈ cone (domain k)) :
    let G := LawPrice (lawGrid P Y T k) (domain k) (mesh k) f.val
    G x * G y ≤ G (x+y) := by
  dsimp only
  rw [e.price_eq k _ _ hx,e.price_eq k _ _ hy,
    e.price_eq k _ (x+y) (fun i hi => add_nonneg (hx i hi) (hy i hi))]
  exact (Lattice.lattice_dual_of_dynamics (mesh_pos k) b.pos a.lower a.upper
    a.power a.sub ht (activity b.A k) (activity_binary b.A k) f (e k) (dual k f)).2
      x hx y hy

end Unified.Laplace30.DualOrder
