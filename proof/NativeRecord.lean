import SchemeExternal
import Group21.RawRecord

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray
open SHEUnified.K2 SHEUnified.K2.FilteredPlane
open SHEG14.Selected (Law Windows)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {k : ℕ} {γ : ℝ} {u : Paths.Field Ω}

theorem nativeMass (A : Windows k) :
    SHEG14.Selected.rate k A.val = Raw.planarRate k (Raw.attach k ⁻¹' A.val) := by
  change Raw.rate k A.val = _
  rw [Raw.rate_eq, Measure.map_apply (Raw.attach_meas k) A.property.1]

/-- Pull back the selected-law windows to the actual plane driver. -/
def nativeWin (hk : 0 < k) (A : Windows k) : Win :=
  ⟨Raw.attach k ⁻¹' A.val, Raw.attach_meas k A.property.1, by
    intro ht
    apply A.property.2
    rw [nativeMass A, Raw.planarRate, smul_apply, smul_eq_mul, ht,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']⟩

variable (D : Raw P F k)

def nativeCount (hk : 0 < k) (A : Windows k) := D.count (nativeWin hk A).val

/-- The mark is deterministic. The original past and the *joint* future
count sigma field suffice. No extension has been made at this stage. -/
theorem nativeLaw (hk : 0 < k) : Law k P F D.points (nativeCount D hk) := by
  constructor
  · exact fun _ hA => D.points_eval hA
  · exact fun A => D.measurable (nativeWin hk A)
  · intro A
    simp only [Raw.points, Measure.map_apply (Raw.attach_meas k) A.property.1]
    exact D.version (nativeWin hk A)
  · intro A
    refine (D.law (nativeWin hk A)).trans ?_
    rw [nativeMass A]
    apply congrArg poissonMeasure
    apply NNReal.eq
    exact (Raw.compensator (k := k) (nativeWin hk A).val).symm
  · intro n A hd
    refine D.disjoint n (fun i => nativeWin hk (A i)) ?_
    intro i j hij
    exact disjoint_left.mpr fun p hp hq => disjoint_left.mp (hd hij)
      (show Raw.attach k p ∈ (A i).val from hp) hq
  · intro t A hA
    exact D.past t (nativeWin hk A) (fun z hz =>
      Real.toNNReal_le_iff_le_coe.mp (show z.1.toNNReal ≤ t from hA (Raw.attach k z) hz))
  · intro t
    apply indep_of_indep_of_le_right (D.future t)
    apply iSup_le
    intro A
    have hA (z : Plane) (hz : z ∈ (nativeWin hk A.val).val) : (t:ℝ) < z.1 :=
      lt_of_not_ge fun h => (A.property (Raw.attach k z) hz).not_ge
        (Real.toNNReal_le_iff_le_coe.mpr h)
    exact le_iSup (fun i : Later t =>
      MeasurableSpace.comap (D.count i.val.val) inferInstance) ⟨nativeWin hk A.val,hA⟩

/-- All nodes, including all rational rectangles outside the proxy grid,
refer to the very same D.N. -/
theorem nativeSheet_eq : D.sheet = physicalSheet D.points (physicalRate k) :=
  funext fun ω => (D.physical ω).1

theorem nativeArray_eq : D.array = packWhite ∘ physicalSheet D.points (physicalRate k) :=
  congrArg (fun s => packWhite ∘ s) (nativeSheet_eq D)

theorem nativeRecord : Recorded P gridIndex D.array D.points (physicalRate k) :=
  D.recorded

def nativeSheetCount (ω : Ω) : Sheets := fun i =>
  ((D.count (Raw.box i.1) ω : ℝ) - countRate k (Raw.box i.1)) / k

theorem nativeSheet_count : D.sheet =ᵐ[P] nativeSheetCount D := by
  filter_upwards [D.simultaneous] with ω hω
  exact funext fun i => (D.slot_sheet ω i).symm.trans (hω i)

def nativeWeight (b : Scheme 2) (γ : ℝ) (k : ℕ) (u : Paths.Field Ω) (g : Test)
    (ω : Ω) : Test := fun z =>
  g z * (Conditional.coefficient b γ k z.2 (u z.1 ω z.2)).toReal

/-- Both parts use the original predictable representative, also at the
atoms. The 1/k scales both the sum and the compensator. -/
def nativeIntegral (b : Scheme 2) (γ : ℝ) (u : Paths.Field Ω) (g : Test)
    (ω : Ω) : ℝ := D.scalar (nativeWeight b γ k u g ω) ω

theorem nativeFormula (b : Scheme 2) (γ : ℝ) (u : Paths.Field Ω) (g : Test) (ω : Ω) :
    nativeIntegral D b γ u g ω =
      ((∫ z, g (z.1.toNNReal,z.2) *
        (Conditional.coefficient b γ k z.2 (u z.1.toNNReal ω z.2)).toReal ∂D.N ω) -
       ∫ z, g (z.1.toNNReal,z.2) *
        (Conditional.coefficient b γ k z.2 (u z.1.toNNReal ω z.2)).toReal ∂Raw.planarRate k) *
        (1/(k:ℝ)) := rfl

theorem nativeWeight_meas (b : Scheme 2) (γ : ℝ) (k : ℕ)
    (hu : Paths.PredictableField F.predictable u) {g : Test} (hg : Measurable g) (ω : Ω) :
    Measurable (nativeWeight b γ k u g ω) := by
  have ha : Measurable (fun z : ℝ≥0 × ℝ => u z.1 ω z.2) :=
    (predictable_measurable F hu).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop)
  exact hg.mul (clip_meas b γ k measurable_snd ha)

/-- Pathwise identity of compensated reads. This applies to each random
multiplier with its own pointwise height, not merely to counts in law. -/
theorem nativeIntegral_eq (b : Scheme 2) (γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) {g : Test} (hg : Measurable g) :
    nativeIntegral D b γ u g = physicalIntegral k D.points (physicalRate k) b γ u g := by
  funext ω
  refine ((D.scalar_eq (nativeWeight_meas b γ k hu hg ω) ω).1).trans ?_
  simp only [nativeWeight,finiteNoise,finiteRead,physicalIntegral,marked,mul_assoc]
  rfl

theorem nativeIntegral_signed (b : Scheme 2) (γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) {g : Test} (hg : Measurable g) :
    nativeIntegral D b γ u g = originalIntegral k D.points (physicalRate k) b γ u g := by
  funext ω
  refine ((D.scalar_eq (nativeWeight_meas b γ k hu hg ω) ω).2).trans ?_
  simp only [nativeWeight,originalIntegral,originalRead,mul_assoc]
  rfl

open scoped CompactlySupported

/-- Just the compact smooth part of the finite tested equation in V8. -/
def NativeWeak (μ : FiniteMeasure ℝ) (b : Scheme 2) (γ : ℝ) (u : Paths.Field Ω) :=
  ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P,
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
      1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
      nativeIntegral D b γ u (block 0 t.toNNReal f) ω

theorem nativeBlock_meas (f : C_c(ℝ,ℝ)) (t : ℝ≥0) : Measurable (block 0 t f) := by
  have he : block 0 t f =
      (Prod.fst ⁻¹' Ioc 0 t).indicator (fun z : ℝ≥0 × ℝ => f z.2) := by
    funext z
    by_cases h : z.1 ∈ Ioc 0 t <;> simp [block,h]
  rw [he]
  exact (f.continuous.measurable.comp measurable_snd).indicator (measurable_fst measurableSet_Ioc)

variable {D} {μ : FiniteMeasure ℝ} {b : Scheme 2}

theorem NativeWeak.stage (eq : NativeWeak D μ b γ u)
    (hu : Paths.PredictableField F.predictable u) :
    StageEq P μ k D.points (physicalRate k) b γ u := by
  intro f hf
  filter_upwards [eq f hf] with ω he
  filter_upwards [he] with t ht
  rw [nativeIntegral_eq D b γ hu (nativeBlock_meas f t.toNNReal)] at ht
  exact ht

theorem NativeWeak.of_signed (eq : OriginalWeak P μ k D.points (physicalRate k) b γ u)
    (hu : Paths.PredictableField F.predictable u) : NativeWeak D μ b γ u := by
  intro f hf
  filter_upwards [eq f hf] with ω he
  filter_upwards [he] with t ht
  rw [nativeIntegral_signed D b γ hu (nativeBlock_meas f t.toNNReal)]
  exact ht

variable (D) [IsProbabilityMeasure P] {X : Ω → Space}

theorem nativeControl (hk : 0 < k) (b : Scheme 2) (h : Admissible 2 γ)
    (hu : Paths.PredictableField F.predictable u) (hx : represents P read X u) :
    AtomicControl P k D.points b γ X u :=
  control_of_physical_law hk (nativeLaw D hk) b h hu hx

/-- The only use of the auxiliary coupling is in proving this estimate
on the original space. The array and integral are native expressions. -/
theorem nativeEstimate (hk : 0 < k) (b : Scheme 2) (h : Admissible 2 γ)
    (hu : Paths.PredictableField F.predictable u) (hx : represents P read X u)
    (T : ℕ) (g : Test) (hg : Good g) (ht : Within T g) :
    AEMeasurable (nativeIntegral D b γ u g) P ∧
    ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞, modulus ε (2 * d^(2:ℝ) + d) ≤ η →
      Accurate P gridIndex b γ g read T X D.array
        (nativeIntegral D b γ u g) (part b γ g read k) ε η d := by
  rw [nativeIntegral_eq D b γ hu hg.1, nativeArray_eq D]
  exact (nativeControl D hk b h hu hx).2 T g hg ht

open SHEUnified.G20Desc
open Unified.Theory14.Source (Cloud)

/-- On a single extension, the original pair and all measurable
compensated reads agree with the projected reference observations on one
event. Even outer probabilities of arbitrary triple events are preserved.
The original measurable space carries no standard Borel assumption. -/
theorem nativeCoupling (hk : 0 < k) (b : Scheme 2) (γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) (X : Ω → Space) :
    ∃ (R : Measure (Ω × Cloud)) (_hR : IsProbabilityMeasure R)
      (M : MarkedPRM planeIndex R (together F rainHistory)),
      (∀ E : Set Ω, R (Prod.fst ⁻¹' E) = P E) ∧
      (∀ t, Measurable[together F rainHistory t,F t] Prod.fst) ∧
      (∀ᵐ z ∂R, D.points z.1 = select (atomic planeIndex hk) (M.N z) ∧
        D.sheet z.1 = finiteSheet M (atomic planeIndex hk) z ∧
        ∀ g, Measurable g → nativeIntegral D b γ u g z.1 =
          pre M (atomic planeIndex hk) b γ (fieldAt Prod.fst u) g z) ∧
      ∀ g, Measurable g → ∀ E : Set ((Space × Sheets) × ℝ),
        P {ω | ((X ω,D.sheet ω),nativeIntegral D b γ u g ω) ∈ E} =
        R {z | ((X z.1,finiteSheet M (atomic planeIndex hk) z),
          pre M (atomic planeIndex hk) b γ (fieldAt Prod.fst u) g z) ∈ E} := by
  obtain ⟨R,hR,M,prob,same,past⟩ := physical_coupling hk (nativeLaw D hk)
  have a := physical_match (N := D.points) (π := Prod.fst) (R := R) M hk same b γ u
  have e : ∀ᵐ z ∂R, D.sheet z.1 = finiteSheet M (atomic planeIndex hk) z ∧
      ∀ g, Measurable g → nativeIntegral D b γ u g z.1 =
        pre M (atomic planeIndex hk) b γ (fieldAt Prod.fst u) g z := by
    filter_upwards [a] with z h
    exact ⟨(congrFun (nativeSheet_eq D) z.1).trans h.1,fun g hg =>
      (congrFun (nativeIntegral_eq D b γ hu hg) z.1).trans (h.2.1 g)⟩
  refine ⟨R,hR,M,prob,past,?_,?_⟩
  · filter_upwards [same,e] with z h1 h2
    exact ⟨h1,h2⟩
  intro g hg E
  rw [← prob]
  apply measure_congr
  filter_upwards [e] with z h
  change (((X z.1,D.sheet z.1),nativeIntegral D b γ u g z.1) ∈ E) ↔ _
  rw [h.1,h.2 g hg]

end SHEClosed.Actual.PathSpace.Group08
end
