import TriHeatGlobal
import Unified.Theory10.Full
import Unified.Theory10.UniqueField

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}

def active (k : ℕ) : Set ℝ := Icc (-(k:ℝ)) k

theorem active_meas (k : ℕ) : MeasurableSet (active k) := measurableSet_Icc
theorem active_bdd (k : ℕ) : Bornology.IsBounded (active k) := isCompact_Icc.isBounded

def band (k : ℕ) (M : ℝ) : Set Stable.Point := bandSet (active k) (Ioc 0 M)

theorem band_meas (k : ℕ) (M : ℝ) : MeasurableSet (band k M) :=
  measurable_snd ((active_meas k).prod measurableSet_Ioc)

theorem band_mem (k : ℕ) (M : ℝ) : ∀ p ∈ band k M, 0 < p.2.2 → p.2.2 ∈ Ioc 0 M :=
  fun _ hp _ => hp.2

def correction (δ : Stable.Index) (M : ℝ) : ℝ := -(∫ z in Ioi M, z ∂marks δ)

def capOp (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (S : ℝ≥0) : Integral P F S :=
  MarkScalarActual.integral D (band_meas k M) measurableSet_Ioc (second_fin hm δ) (band_mem k M) S

theorem capSpec (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (S : ℝ≥0) :
    MarkScalar (capOp D k hm S) D (band k M) :=
  MarkScalarActual.spec D (band_meas k M) measurableSet_Ioc (second_fin hm δ) (band_mem k M) S

theorem capJump (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (hf : Group16Stop.FieldL2 P F S f) :
    Tail.Jump Conv.basis D (input S f) 0 S (band k M) ((capOp D k hm S).vector (input S f)) :=
  MarkScalarActual.vector_spec D (band_meas k M) measurableSet_Ioc (second_fin hm δ)
    (band_mem k M) (hf.drive_input _ (scalar_mul F 1))

omit m in
theorem source_short (hSR : S ≤ R) (U : Set Stable.Point) (f : ScalarField Ω) :
    MarkScalarActual.source U R (stopField (liftTime (fun _ => S)) f) =
    MarkScalarActual.source U S f := by
  funext z
  simp only [MarkScalarActual.source,markedSlice,stopField,liftTime,WithTop.coe_le_coe]
  by_cases h : z.2 ∈ U
  · by_cases e : 0 < z.2.1
    · by_cases l : z.2.1 ≤ S
      · simp [h,e,l,l.trans hSR]
      by_cases r : z.2.1 ≤ R <;> simp [h,e,l,r]
    simp [h,e]
  simp [h]

omit m in
theorem adjoint_input (hSR : S ≤ R) {A : Restrict.Reader} (ha : Restrict.Cut S (fun _ => 1) A)
    (f : ScalarField Ω) (x : Conv.Space) :
    coord (A.adjoint x) (input R f) = coord x (input S f) := by
  funext t ω y
  rw [coord,coord,ContinuousLinearMap.adjoint_inner_left]
  simp only [input,drive,freeHeat]
  split
  · rw [map_smul,early_atom hSR ha]
  rw [map_zero]

omit m in
theorem coord_stop (x : Conv.Space) (f : ScalarField Ω) (S : ℝ≥0) :
    stopField (liftTime (fun _ => S)) (coord x (input S f)) = coord x (input S f) := by
  funext t ω y
  by_cases ht : 0 < t
  · by_cases hl : t ≤ S
    · rw [stopField,ite_eq_left ⟨ht,WithTop.coe_le_coe.mpr hl⟩]
    rw [stopField,ite_eq_right (fun e => hl (WithTop.coe_le_coe.mp e.2))]
    simp [coord,input,drive,freeHeat,late_atom hl]
  simp [stopField,liftTime,ht,coord,input,drive]

theorem cap_cut (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (hSR : S ≤ R)
    (hf : Group16Stop.FieldL2 P F R f)
    {A : Restrict.Reader} (ha : Restrict.Cut S (fun _ => 1) A) :
    ∀ᵐ ω ∂P, A ((capOp D k hm R).vector (input R f) R ω) =
      (capOp D k hm S).vector (input S f) S ω := by
  have hr : InputL2 P F R (input R f) := hf.drive_input _ (scalar_mul F 1)
  have hs : InputL2 P F S (input S f) := (short_field hf hSR).drive_input _ (scalar_mul F 1)
  have h (x : Conv.Space) : ∀ᵐ ω ∂P, ⟪x,A ((capOp D k hm R).vector (input R f) R ω)⟫ =
      ⟪x,(capOp D k hm S).vector (input S f) S ω⟫ := by
    have hi : Compensated D (MarkScalarActual.source (band k M) S (coord x (input S f)))
        ((capOp D k hm S).scalar (coord x (input S f))) :=
      capSpec D k hm S _ (hs.coord_mem x)
    have hj : Compensated D (MarkScalarActual.source (band k M) S
        (stopField (liftTime (fun _ => S)) (coord x (input S f))))
        ((capOp D k hm R).scalar (coord (A.adjoint x) (input R f))) := by
      have hv : Compensated D (MarkScalarActual.source (band k M) R
          (coord (A.adjoint x) (input R f)))
          ((capOp D k hm R).scalar (coord (A.adjoint x) (input R f))) :=
        capSpec D k hm R _ (hr.coord_mem (A.adjoint x))
      have he := source_short hSR (band k M) (coord x (input S f))
      rw [coord_stop] at he
      rw [coord_stop,← he,← adjoint_input hSR ha]
      exact hv
    filter_upwards [(capOp D k hm R).test _ hr (A.adjoint x),(capOp D k hm S).test _ hs x,
      MarkScalarActual.compensated_stop hi hj (σ:=fun _ => S) (isStoppingTime_const F S)]
        with ω he hl hn
    rw [← ContinuousLinearMap.adjoint_inner_left,he,hl,hn,min_eq_left hSR]
  filter_upwards [ae_all_iff.mpr fun i => h (Conv.basis i)] with ω he
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,he i]

theorem cap_early (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (hSR : S ≤ R)
    (hf : Group16Stop.FieldL2 P F R f) :
    ∀ᵐ ω ∂P, ⇑((capOp D k hm R).vector (input R f) R ω) =ᵐ[Clock.spaceTime S]
      ⇑((capOp D k hm S).vector (input S f) S ω) := by
  obtain ⟨A,ha⟩ := Restrict.make_cut S (fun _ => 1) measurable_const
    ⟨1,zero_le_one,fun _ _ => (abs_one (α:=ℝ)).le⟩
  filter_upwards [cap_cut D k hm hSR hf ha] with ω he
  rw [← he,ClockRoot.strip_eq]
  apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
  filter_upwards [ha ((capOp D k hm R).vector (input R f) R ω)] with z hz
  intro hh
  rw [hz,indicator_of_mem (show z ∈ Restrict.strip S from hh),one_mul]

end SHEUnified.TriHeat
end
