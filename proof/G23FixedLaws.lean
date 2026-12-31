import G23Kernel
import Unified.Local16.RegBoundsEnergy
import Unified.DotTakeover.StableFullArray

/-! Fixed coefficients on the original filtered spaces.  The window is
carried by Scheme, so the white case is on the entire spatial line.
Each law uses the driver of its own equation, with all rational channels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
namespace G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u

abbrev Regular (a : ℝ) := {b : Scheme a // b ≠ .power}
abbrev WhiteData := Sheet .all → ℝ
abbrev MarkedData := Data .all

def cell (i : Sheet .all) : SpatialCell where
  carrier := Ioc (i.val.2.1 : ℝ) (i.val.2.2 : ℝ)
  measurable := measurableSet_Ioc
  finiteVolume := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

section Records
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : Paths.Process Ω} {v : Paths.Field Ω}
  {a : ℝ} {μ : State} {D : Type*} [MeasurableSpace D]

def whiteRecord (W : WhiteNoise P ℱ) (ω : Ω) : WhiteData :=
  fun i => Gaussian.driver W ((cell i).rectangle (startQ i.val) (stopQ i.val)) ω

theorem white_meas (W : WhiteNoise P ℱ) : Measurable (whiteRecord W) :=
  measurable_pi_iff.mpr fun i => (W.measurable
    ((cell i).rectangle (startQ i.val) (stopQ i.val))).const_mul (Real.sqrt 2)

theorem white_unscale (W : WhiteNoise P ℱ) (ω : Ω) (i : Sheet .all) :
    whiteRecord W ω i / Real.sqrt 2 =
      W.value ((cell i).rectangle (startQ i.val) (stopQ i.val)) ω :=
  mul_div_cancel_left₀ _ (show Real.sqrt 2 ≠ 0 by positivity)

open Classical in
/-- An arbitrary constant path on the single exceptional event. -/
def path (μ : State) (X : Paths.Process Ω) (ω : Ω) : Path :=
  if h : IsCadlag (fun t => X t ω) then ⟨_,h⟩ else ⟨fun _ => μ,continuous_const.isCadlag⟩

omit [IsProbabilityMeasure P] in
theorem path_agrees (data : Paths.WeakData P ℱ a μ X v) :
    ∀ᵐ ω ∂P, ∀ t, (path μ X ω).val t = X t ω := by
  filter_upwards [data.cadlag] with ω hω t
  simp [path,hω]

variable [ℱ.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem path_meas (data : Paths.WeakData P ℱ a μ X v) : Measurable (path μ X) := by
  classical
  have he : MeasurableSet {ω | IsCadlag (fun t => X t ω)} := by
    apply MeasurableSet.of_compl
    exact ℱ.le 0 _ (Filtration.IsComplete.measurableSet_of_null
      (𝓕 := ℱ) (μ := P) (ae_iff.mp data.cadlag) 0)
  have ht (t : ℝ≥0) : Measurable (fun ω => (path μ X ω).val t) := by
    have e : (fun ω => (path μ X ω).val t) =
        (fun ω => if IsCadlag (fun s => X s ω) then X t ω else μ) := by
      funext ω
      by_cases hω : IsCadlag (fun s => X s ω) <;> simp [path,hω]
    rw [e]
    exact Measurable.ite he ((data.adapted t).mono (ℱ.le t) le_rfl) measurable_const
  exact (measurable_pi_iff.mpr ht).subtype_mk (h := fun ω => (path μ X ω).property)

def law (P : Measure Ω) [IsProbabilityMeasure P] (μ : State) (X : Paths.Process Ω)
    (A : Ω → D) : ProbabilityMeasure (Joint D) :=
  P.toProbabilityMeasure.map (fun ω => (path μ X ω,A ω))

theorem law_start (data : Paths.WeakData P ℱ a μ X v) {A : Ω → D} (hA : Measurable A) :
    ∀ᵐ x ∂(law P μ X A : Measure (Joint D)), initial x = μ := by
  change ∀ᵐ x ∂(P.map (fun ω => (path μ X ω,A ω))), initial x = μ
  apply (ae_map_iff (p := fun x : Joint D => initial x = μ)
    ((path_meas data).prodMk hA).aemeasurable (initial_meas (measurableSet_singleton μ))).mpr
  filter_upwards [path_agrees data,data.initial] with ω hω hμ
  exact (hω 0).trans hμ

/-- Exact identification with the joint distribution of the original
positive-time slices and the full array.  No modification at a random
list of times and no choice of labels for the samples occurs here. -/
theorem law_read (data : Paths.WeakData P ℱ a μ X v) {A : Ω → D} (hA : Measurable A)
    (s : Finset Positive) :
    (law P μ X A).map (read s) =
      P.toProbabilityMeasure.map (fun ω => ((fun i : s => X i.val.val ω),A ω)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map (fun ω => (path μ X ω,A ω))).map (read s) = _
  rw [Measure.map_map (read_meas s) ((path_meas data).prodMk hA)]
  apply Measure.map_congr
  filter_upwards [path_agrees data] with ω hω
  exact Prod.ext (funext fun i => hω i.val.val) rfl

end Records

/-- All spaces are allowed to vary with the initial measure and the index.
The driver and solution below live on the very same space. -/
structure Space where
  Ω : Type u
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  ℱ : Filtration ℝ≥0 m
  [complete : ℱ.IsComplete P]
  [rc : ℱ.IsRightContinuous]

attribute [local instance] Space.m Space.prob Space.complete Space.rc

def WhiteLaw (b : Regular 2) (γ : ℝ) (μ : State) (R : ProbabilityMeasure (Joint WhiteData)) :
    Prop :=
  RootAux.Admissible 2 γ ∧ ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
    (X : Paths.Process S.Ω) (v : Paths.Field S.Ω),
      ClockRoot.WhiteEquation W b.val γ μ X v ∧ R = law S.P μ X (whiteRecord W)

def MarkedLaw {α : Stable.Index} (b : Regular α.val) (γ : ℝ) (μ : State)
    (R : ProbabilityMeasure (Joint MarkedData)) : Prop :=
  RootAux.Admissible α.val γ ∧ ∃ (S : Space.{u}) (N : Stable.MarkedPRM α S.P S.ℱ)
    (X : Paths.Process S.Ω) (v : Paths.Field S.Ω),
      ClockRoot.MarkedEquation N b.val γ μ X v ∧ R = law S.P μ X (fullArray N .all)

theorem white_start {b : Regular 2} {γ : ℝ} {μ : State}
    {R : ProbabilityMeasure (Joint WhiteData)} (h : WhiteLaw.{u} b γ μ R) :
    ∀ᵐ x ∂(R : Measure (Joint WhiteData)), initial x = μ := by
  obtain ⟨_,S,W,X,v,hX,rfl⟩ := h
  exact law_start hX.choose (white_meas W)

theorem marked_start {α : Stable.Index} {b : Regular α.val} {γ : ℝ} {μ : State}
    {R : ProbabilityMeasure (Joint MarkedData)} (h : MarkedLaw.{u} (α := α) b γ μ R) :
    ∀ᵐ x ∂(R : Measure (Joint MarkedData)), initial x = μ := by
  obtain ⟨_,S,N,X,v,hX,rfl⟩ := h
  exact law_start hX.choose (fullArray_meas_filtered N .all)

theorem fixed_coefficient_borel_laws_white (b : Regular 2) (γ : ℝ)
    (limit : FixedLimit (WhiteLaw.{u} b γ))
    (Q : State → ProbabilityMeasure (Joint WhiteData))
    (existsQ : ∀ μ, WhiteLaw.{u} b γ μ (Q μ))
    (unique : ∀ μ R, WhiteLaw.{u} b γ μ R → R = Q μ) : IsKernel Q :=
  kernel_of_limit limit existsQ unique (fun μ => white_start (existsQ μ))

theorem fixed_coefficient_borel_laws_marked (α : Stable.Index) (b : Regular α.val) (γ : ℝ)
    (limit : FixedLimit (MarkedLaw.{u} (α := α) b γ))
    (Q : State → ProbabilityMeasure (Joint MarkedData))
    (existsQ : ∀ μ, MarkedLaw.{u} (α := α) b γ μ (Q μ))
    (unique : ∀ μ R, MarkedLaw.{u} (α := α) b γ μ R → R = Q μ) : IsKernel Q :=
  kernel_of_limit limit existsQ unique (fun μ => marked_start (existsQ μ))

end G23.JointLaw
