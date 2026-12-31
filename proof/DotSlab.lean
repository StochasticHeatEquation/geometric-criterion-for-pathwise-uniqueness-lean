import DotFullDriver
import Unified.DotTakeover.G23Coefficient

/-! G23 coefficient convergence on the space of all observed densities
and their one complete driver array. Integer horizon T+1 is slab T.
The endpoint change is an equality of measures, never an assumption on
the values of the integrand at the terminal time. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}

theorem slab_clock (T : ℕ) : slabs T = Clock.spaceTime (↑(T+1 : ℕ)) := by
  rw [Nat.cast_add,Nat.cast_one,ClockRoot.strip_eq]
  exact G23.Coefficient.Parameters.slab_eq T

def relabel {μ ν : Measure Plane} {q : ℝ≥0∞} (e : μ = ν) (x : Lp ℝ q μ) : Lp ℝ q ν :=
  e ▸ x

theorem continuous_relabel {μ ν : Measure Plane} {q : ℝ≥0∞} [Fact (1 ≤ q)] (e : μ = ν) :
    Continuous (relabel (q:=q) e) := by
  subst ν
  exact continuous_id

theorem relabel_rep {μ ν : Measure Plane} {q : ℝ≥0∞} (e : μ = ν)
    {x : Lp ℝ q μ} {f : Plane → ℝ} (h : ⇑x =ᵐ[μ] f) :
    ⇑(relabel e x) =ᵐ[ν] f := by
  subst ν
  exact h

def project (r : Parameters) (T : ℕ) (i : Fin m) (x : Extended slabs m r.p) :
    Lp ℝ r.p (Clock.spaceTime (↑(T+1 : ℕ))) :=
  relabel (slab_clock T) ((x.2 i).val T)

theorem project_cont (r : Parameters) (T : ℕ) (i : Fin m) :
    Continuous (project r T i) := by
  have hc : Continuous (fun x : Extended slabs m r.p => x.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (continuous_relabel (q:=r.p) (slab_clock T)).comp
    ((continuous_apply T).comp (continuous_subtypeVal.comp hc))

def packed (r : Parameters) (x : Extended slabs m r.p) : ArrayR := x.1.2

theorem packed_cont (r : Parameters) : Continuous (packed (m:=m) r) :=
  continuous_snd.comp continuous_fst

/-- Density coordinates are the original nonnegative predictable fields.
Only their a.e. L¹ representative is needed since the other projection
is the same class by construction of E. -/
structure Realized (P : Measure Ω) (F₀ : Filtration ℝ≥0 mΩ)
    (X : Ω → Observed slabs m) (v : Fin m → Paths.Field Ω) : Prop where
  pred : ∀ i, Paths.PredictableField F₀.predictable (v i)
  density : ∀ i T, ∀ᵐ ω ∂P, ⇑(((X ω).1 i).val T).1 =ᵐ[slabs T] ClockRoot.realField (v i) ω

def coeffField (r : Parameters) (s : Scheme r.a) (v : Paths.Field Ω) :=
  ClockRoot.realField (amplitude s r.γ v)

theorem Realized.source {X : Ω → Observed slabs m} {v : Fin m → Paths.Field Ω}
    (h : Realized P F₀ X v) (r : Parameters) (s : Scheme r.a) (T : ℕ) (i : Fin m) :
    Source P F₀ (T+1) (fun ω => r.append s (X ω)) (fun x => ⇑(project r T i x))
      (coeffField r s (v i)) := by
  have hp := amplitude_pred s r.γ (h.pred i)
  refine ⟨ClockRoot.realField_meas hp,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F₀.predictable
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => amplitude s r.γ (v i) z.1.1 z.1.2 z.2) := hp
    simp only [PredictableField,sample,coeffField,ClockRoot.realField,Real.toNNReal_coe]
    exact NNReal.continuous_coe.measurable.comp hm
  · filter_upwards [h.density i T] with ω hw
    exact relabel_rep (slab_clock T)
      ((r.representative s ((X ω).1 i) T _ hw).trans (Eventually.of_forall (r.actual_formula s (v i) ω)))

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}

/-- The regime may be fixed or exhausting. The latter requires neither
monotonicity nor a rate of growth for the intervals. -/
theorem extended_law {s : ℕ → Scheme r.a} {b : Scheme r.a} (reg : r.Regime s b)
    (law : TendstoInDistribution X atTop L Pn P) :
    TendstoInDistribution (fun n ω => r.append (s n) (X n ω)) atTop
      (fun ω => r.append b (L ω)) Pn P := by
  refine ⟨fun n => (r.append_continuous (s n)).measurable.comp_aemeasurable
    (law.forall_aemeasurable n),
    (r.append_continuous b).measurable.comp_aemeasurable law.aemeasurable_limit,?_⟩
  exact r.joint_convergence reg (fun n => (Pn n).toProbabilityMeasure)
    P.toProbabilityMeasure X L law.forall_aemeasurable law.aemeasurable_limit law.tendsto

end DotIntegrals.Regularization
end
