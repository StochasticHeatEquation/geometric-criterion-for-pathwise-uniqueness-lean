import Unified.Local16.RegBoundsEnergy
import Unified.Local16.RegBoundsProjection
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Conditional (Scheme)
open Unified.Local16
variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : Stable.MarkedPRM α P F}

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {B : ℝ≥0} {e : Scheme a} {L : ClockRoot.Driver P F a}

open Unified.Local18.Reuse17.Physical
open Unified.Local18.Focus (focus)
variable {c : Scheme 2} {d : Scheme α.val}

/-- The initial measure can be singular. Only positive times use a heat density. -/
def heatMeasure (μ : FiniteMeasure ℝ) (t : ℝ≥0) : Measure ℝ :=
  if t = 0 then μ.toMeasure else volume.withDensity (fun x => ENNReal.ofReal (evolve μ t x))

/-- Common conclusions for a mixed weak equation. No fixed-time density
assumption is made, including at time zero. -/
structure Heat (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  martingale : Martingale (mass X) F P
  projection : heatProjection P F X
  law : Local18.HeatLaw P μ X
  mean : ∀ t, P.bind (fun ω => (X t ω : Measure ℝ)) = heatMeasure μ t
  conditional : ∀ {s t : ℝ≥0}, s < t → ∀ {A : Set Ω}, MeasurableSet[F s] A →
    meanMeasure (P.restrict A) (X t) =
      diffuse ((t:ℝ)-s) (meanMeasure (P.restrict A) (X s))
  field : ∀ T : ℝ≥0, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T),
    Integrable (fun ω => (u p.1.toNNReal ω p.2 : ℝ)) P ∧
    (∫ ω, (u p.1.toNNReal ω p.2 : ℝ) ∂P) = evolve μ p.1 p.2

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem mixed_heat (data : Paths.WeakData P F a μ X u)
    (op : TrueOperator P F X) : Heat P F μ X u := by
  have hq := mixed_heat_projection data op
  have hm := mixed_mass_martingale data hq
  have law := heat_law_without_fixed data op hm
  refine ⟨hm,hq,law,?_,fun {_ _} hst {_} hA =>
    conditional_measure data op hm hst hA,field_mean_real data law⟩
  intro t
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,heatMeasure,ite_eq_left rfl]
    exact mean_zero data
  · rw [heatMeasure,ite_eq_right ht.ne']
    exact (law t ht).2

theorem white_mixed (data : Paths.WeakData P F 2 μ X u)
    (q : Gaussian.RootInput W 1 μ X b) (hr : RootMoment P 2 b) :
    Heat P F μ X u ∧ WhiteTerminal W μ X b :=
  ⟨mixed_heat data (white_operator q hr),white_terminal data q⟩

theorem marked_mixed (data : Paths.WeakData P F α.val μ X u)
    (q : Stable.RootInput D 1 μ X b) (hr : RootMoment P α.val b) :
    Heat P F μ X u ∧ JumpTerminal D μ X b :=
  ⟨mixed_heat data (jump_operator q hr),jump_terminal data q⟩

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem Heat.focus_window (h : Heat P F μ X u) {v r : ℝ} {A : Set ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (k : ℝ) (ha : MeasurableSet A) :
    Integrable (fun ω => ∫ y in A, heatKernel r y
      ∂(focus v k 0 (X (1-v).toNNReal ω) : Measure ℝ)) P ∧
    (∫ ω, (∫ y in A, heatKernel r y ∂(focus v k 0 (X (1-v).toNNReal ω) : Measure ℝ)) ∂P) =
      v^(-k) * ∫ x, (∫ z in (fun z : ℝ => z / Real.sqrt v) ⁻¹' A,
        heatKernel (1-v) (z-x) * heatKernel (r*v) z) ∂(μ : Measure ℝ) :=
  Local18.focus_window h.law hv hr k ha

structure Bounds (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ) (B : ℝ≥0)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u b : Paths.Field Ω) : Prop where
  energy : Energy P a γ u b B
  moment : ∀ T : ℝ≥0,
    Integrable (fun ω => (physicalNorm u T ω).toReal) P ∧
    Integrable (fun ω => (physicalRoot a b T ω).toReal) P ∧
    (∫ ω, (physicalNorm u T ω).toReal ∂P) + (∫ ω, (physicalRoot a b T ω).toReal ∂P)
      ≤ (ClockRoot.constant T a γ B).toReal
  heat : Heat P F μ X u

/-- All hypotheses after the weak equation are discharged by the preceding
lemmas. In particular no average mass input occurs in this theorem. -/
theorem white_equation (h : ClockRoot.WhiteEquation W c γ μ X u)
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hB : μ.mass ≤ B) :
    Bounds P F 2 γ B μ X u (amplitude c γ u) ∧ WhiteTerminal W μ X (amplitude c γ u) := by
  have q := Gaussian.root_input W h
  have hl := white_budget h.choose q
  have ha : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  have en := energy (L:=.white W) (e:=c) (X:=X) ha hB h hl
  obtain ⟨law,term⟩ := white_mixed h.choose q (white_roots ha h hl)
  exact ⟨⟨en,real_moments en h.choose.predictable q.predictable,law⟩,term⟩

theorem marked_equation (h : ClockRoot.MarkedEquation D d γ μ X u)
    (hg : 1/α.val ≤ γ ∧ γ < 1) (hB : μ.mass ≤ B) :
    Bounds P F α.val γ B μ X u (amplitude d γ u) ∧ JumpTerminal D μ X (amplitude d γ u) := by
  have q := Stable.root_input h
  have hl := jump_budget h.choose q
  have ha : RootAux.Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg.1,hg.2⟩
  have en := energy (L:=.marked D) (e:=d) (X:=X) ha hB h hl
  obtain ⟨law,term⟩ := marked_mixed h.choose q (jump_roots ha h hl)
  exact ⟨⟨en,real_moments en h.choose.predictable q.predictable,law⟩,term⟩

end RegularizedBounds
