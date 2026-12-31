import Unified.Local20.WindowTime

/-! Measurable stopped starts and finite-valued localization. The random
Poisson measure here is the actual post-stop restriction of D.N. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def sample (X : Paths.Process Ω) (τ : Ω → ℝ≥0) (ω : Ω) := X (τ ω) ω
def signed (X Y : Paths.Process Ω) (τ : Ω → ℝ≥0) (h : ℝ≥0) (k x : ℝ) :=
  startAt (sample X τ) (sample Y τ) h k x

def Mass (P : Measure Ω) (X : Paths.Process Ω) (τ : Ω → ℝ≥0) :=
  Integrable (fun ω => (sample X τ ω : Measure ℝ).real univ) P

theorem event_meas (hτ : Stopped F τ) (t : ℝ≥0) : MeasurableSet[F t] {ω | τ ω = t} := by
  simpa only [WithTop.coe_eq_coe] using hτ.measurableSet_eq t

theorem paste_integrable {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : (range τ).Finite)
    (hi : ∀ t ∈ range τ, IntegrableOn f {ω | τ ω = t} P) : Integrable f P := by
  have h : (⋃ t ∈ range τ, {ω | τ ω = t}) = (univ : Set Ω) := by
    ext ω
    exact iff_of_true (mem_iUnion₂.mpr ⟨τ ω,mem_range_self _,rfl⟩) (mem_univ _)
  have g := (integrableOn_finite_biUnion (t := fun t => {ω | τ ω = t}) hf).mpr hi
  rwa [h,integrableOn_univ] at g

theorem finite_mass (hτ : Stopped F τ) (hf : (range τ).Finite)
    (hi : ∀ t ∈ range τ, Integrable (fun ω => (X t ω : Measure ℝ).real univ) P) :
    Mass P X τ := by
  apply paste_integrable hf
  intro t ht
  refine (hi t ht).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (F.le t _ (event_meas hτ t))] with ω hw
  exact congrArg (fun r => (X r ω : Measure ℝ).real univ) (Eq.symm hw)

theorem stopped_data [F.IsComplete P] {α : ℝ} {μ ν : FiniteMeasure ℝ}
    (hτ : Stopped F τ) (hh : 0 < h) (k x : ℝ)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (ix : Mass P X τ) (iy : Mass P Y τ) :
    let σ := signed X Y τ h k x
    Measurable[unitF hτ hh 0] (fun ω => (σ ω).totalVariation) ∧
    (∀ A : Set ℝ, MeasurableSet A → Measurable[unitF hτ hh 0] (fun ω => σ ω A)) ∧
    Integrable (fun ω => (σ ω).totalVariation.real univ) P := by
  have mx := Shift.read_stopping hτ px.adapted px.cadlag
  have my := Shift.read_stopping hτ py.adapted py.cadlag
  have ph : (0:ℝ) < h := hh
  rw [unit_zero]
  exact ⟨(start_meas mx my ph k x).1,(start_meas mx my ph k x).2,
    start_int hτ.measurableSpace_le mx my ix iy ph k x⟩

theorem stopped_jordan [F.IsComplete P] {α : ℝ} {μ ν : FiniteMeasure ℝ}
    (hτ : Stopped F τ) (hh : 0 < h) (k x : ℝ)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (ix : Mass P X τ) (iy : Mass P Y τ) :
    let σ := signed X Y τ h k x
    Measurable[hτ.measurableSpace] (posStart ∘ σ) ∧
    Measurable[hτ.measurableSpace] (negStart ∘ σ) ∧
    Integrable (fun ω => ((posStart (σ ω)).mass : ℝ)) P ∧
    Integrable (fun ω => ((negStart (σ ω)).mass : ℝ)) P := by
  have hd := stopped_data hτ hh k x px py ix iy
  dsimp only at hd
  rw [unit_zero] at hd
  obtain ⟨m1,m2⟩ := jordan_meas hd.1 hd.2.1
  exact ⟨m1,m2,jordan_mass hd.2.2 fun A hA => (hd.2.1 A hA).mono hτ.measurableSpace_le le_rfl⟩

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] {a : Stable.Index}

theorem prm_event (D : Stable.MarkedPRM a P F) (hτ : Stopped F τ)
    {ω : Ω} {t : ℝ≥0} (hw : τ ω = t) :
    (Shift.randomPRM D hτ).N ω = (Shift.randomPRM D (isStoppingTime_const F t)).N ω := by
  change Shift.shiftedMeasure D (τ ω) ω = Shift.shiftedMeasure D t ω
  rw [hw]

end Unified.Local20.Window

#check Unified.Local20.Window.stopped_jordan
#print axioms Unified.Local20.Window.finite_mass
#print axioms Unified.Local20.Window.stopped_data
#print axioms Unified.Local20.Window.stopped_jordan
#print axioms Unified.Local20.Window.prm_event
