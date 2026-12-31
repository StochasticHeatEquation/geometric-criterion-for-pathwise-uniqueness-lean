import Unified.Laplace30.OrderGrid
import Unified.Laplace30.OrderBorel
import Unified.Local16.StrongOrderActual
import Unified.Local16.StrongRegularInput

/-! Ordinary regularized solutions. Both statements use the original
filtration, arbitrary deterministic finite starts, and a single driver. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder

open Local16 (SchemePath)
open Local16.ClockRoot (Driver)
open Local16.Strong (Fixed track onInput)
open Local16.RootAux (Admissible)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray)
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {α γ : ℝ} {d : Driver P F α} {b : Fixed α}
    {U V : State → Paths.Process Ω} {μ ν : State}

/-- Existence of an ordinary solution at every deterministic start on
the same physical input. This makes no simultaneous pathwise assertion. -/
def Physical (d : Driver P F α) (b : Fixed α) (γ : ℝ) (U : State → Paths.Process Ω) : Prop :=
  ∀ μ, ∃ u, SchemePath d b.scheme γ μ (U μ) u

theorem physical_exists (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    ∃ U : State → Paths.Process Ω, Physical d b γ U := by
  cases d with
  | white W =>
    obtain ⟨_,_,_,_,f,_,_,all⟩ := Local16.Strong.white_on_every_input.{w} b a
    refine ⟨fun μ => track (onInput f μ (whiteRecord W)), fun μ => ?_⟩
    exact ⟨leftDensity _,((all W).2 μ).1⟩
  | @marked δ D =>
    obtain ⟨_,_,_,_,f,_,_,all⟩ := Local16.Strong.marked_on_every_input.{w} δ b a
    refine ⟨fun μ => track (onInput f μ (fullArray D .all)), fun μ => ?_⟩
    exact ⟨leftDensity _,((all D).2 μ).1⟩

theorem Physical.heat (h : Physical d b γ U) (μ : State) : Local18.HeatLaw P μ (U μ) := by
  obtain ⟨u,hu⟩ := h μ
  exact (Local16.regularized_bounds (L:=d) (c:=b.scheme) hu (B:=μ.mass) le_rfl).1.heat.law

theorem Physical.adapted (h : Physical d b γ U) (μ : State) : Adapted F (U μ) := by
  obtain ⟨u,hu⟩ := h μ
  exact (Local16.Strong.path_equation (d:=d) (c:=b.scheme) hu).2.1.adapted

theorem Physical.ordered (h : Physical d b γ U) (hμ : μ.toMeasure ≤ ν.toMeasure) :
    ∀ᵐ ω ∂P, ∀ t, (U μ t ω).toMeasure ≤ (U ν t ω).toMeasure := by
  obtain ⟨u,hu⟩ := h μ
  obtain ⟨v,hv⟩ := h ν
  exact Local16.Strong.pathwise_order (d:=d) (b:=b) hu hv hμ

theorem Physical.law_eq (h : Physical d b γ U) (k : Physical d b γ V) (T : ℝ≥0) :
    laws P U T = laws P V T := by
  funext μ
  obtain ⟨u,hu⟩ := h μ
  obtain ⟨v,hv⟩ := k μ
  exact Measure.map_congr
    ((Local16.Strong.pathwise_unique (d:=d) (b:=b) hu hv).mono fun ω e => e.1 T)

theorem Physical.decreasing (h : Physical d b γ U) (ht : 0 < T)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (hμ : μ.toMeasure ≤ ν.toMeasure) :
    value (laws P U T) f ν ≤ value (laws P U T) f μ := by
  rw [law_value (U:=U) ht (h.heat ν) hf,law_value (U:=U) ht (h.heat μ) hf]
  have hi (ρ : State) : Integrable (fun ω => payoff f (U ρ T ω)) P := by
    exact Integrable.of_bound ((hf.obs_meas.neg.exp.comp
      (h.heat ρ T ht).1).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans (hf.payoff_le _))
  refine integral_mono_ae (hi ν) (hi μ) ?_
  filter_upwards [h.ordered hμ] with ω ho
  exact Real.exp_le_exp.mpr (neg_le_neg (integral_mono_measure (ho T)
    (ae_of_all _ hf.nonneg) (hf.int (U ν T ω))))

theorem Physical.borel (h : Physical d b γ U) (ht : 0 < T)
    (hcont : ContinuousCorrelation P T ν (U (μ+ν)) (U μ)) :
    BorelCorrelation P T ν (U (μ+ν)) (U μ) :=
  all_borel ht (h.adapted _) (h.adapted _) (h.heat _) (h.heat _) (h.heat ν)
    (h.ordered (μ:=μ) (ν:=μ+ν) (Measure.le_add_right le_rfl)) hcont

/-- Only the named mesh and continuous-correlation inputs remain at this
entry. The bound on g and that on ψ are unrelated to the bound on f. -/
theorem laplace_order_proof (a : Admissible α γ) (ht : 0 < T)
    (h : Physical d b γ U) {Y : GridFamily Ω} (hp : GridPass P U T Y)
    (hc : GridComparison P b a.lower a.upper a.power a.sub T Y)
    (hs : ∀ μ ν : State, ContinuousCorrelation P T ν (U (μ+ν)) (U μ)) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ μ ν : State, BorelCorrelation P T ν (U (μ+ν)) (U μ) := by
  refine ⟨?_,fun μ ν => h.borel ht (hs μ ν)⟩
  rintro f hn ⟨B,hb⟩ hd he
  exact continuum_laplace b a.lower a.upper a.power a.sub ht hp hc h.heat hn hb hd he

end Unified.Laplace30.DualOrder
