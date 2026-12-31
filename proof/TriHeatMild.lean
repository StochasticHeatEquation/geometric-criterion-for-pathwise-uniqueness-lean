import TriHeatFix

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

variable {c : ℝ} {B : Integral P F S}

def iterateField (B : Integral P F S) (h : RootAux.Admissible a γ) (k : ℕ)
    (c : ℝ) (ν : FiniteMeasure ℝ) (u : Paths.Field Ω) (f : ScalarField Ω) : ScalarField Ω :=
  heat Ω ν + K B freeRows (scalar Ω 1) (scalar Ω c) (gField h k u f)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem lipRate_nn (B : Integral P F S) (c : ℝ) (hη : 0 < η) : 0 ≤ lipRate B c η := by
  unfold lipRate
  positivity

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem iterate_weighted (ha : ScalarAdapted B) (h : RootAux.Admissible a γ)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (hf : Weighted P F S η f) :
    Weighted P F S η (iterateField B h k c ν u f) := by
  have hg := hf.gField_mem h hk hu
  have hs := linear_mild_inputs B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    (hg.field hη)
  exact (heat_weighted ν hη).add ⟨hs.1.pred,ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2) (hs.2.2 η hη (energy_fin hg.2))⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem iterate_diff (ha : ScalarAdapted B) (h : RootAux.Admissible a γ)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    normη P S η (iterateField B h k c ν u f - iterateField B h k c ν u g) ≤
      ENNReal.ofReal (lipRate B c η * (constants h).slope k) * normη P S η (f-g) := by
  have hf' := hf.gField_mem h hk hu
  have hg' := hg.gField_mem h hk hu
  have hs := K_sub_ae B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    (hf'.field hη) (hg'.field hη)
  have hl := linear_mild_inputs B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    ((hf'.sub hg').field hη)
  rw [iterateField,iterateField,add_sub_add_left_eq_sub,← norm_congr hs,
    ENNReal.ofReal_mul (lipRate_nn B c hη),mul_assoc]
  exact (hl.2.2 η hη (energy_fin (hf'.sub hg').2)).trans
    (mul_le_mul_right (gField_difference hf.1 hg.1 h hk hu) _)

def input (S : ℝ≥0) (f : ScalarField Ω) : Input Ω :=
  Theory10.drive Theory10.freeHeat S (scalar Ω 1) f

def mildValue (S : ℝ≥0) (ν : FiniteMeasure ℝ) (c : ℝ) (g : ScalarField Ω)
    (N : ℝ≥0 → Ω → Conv.Space) (ω : Ω) : (ℝ × ℝ) → ℝ :=
  ⇑(Conv.init S ν) + Group16Stop.value Theory10.freeHeat (scalar Ω c) g (N S) ω

/-- Actual finite-variance operator equation, with its original compensating
drift and its Hilbert-valued vector integral. -/
theorem solve_finite (B : Integral P F S) (ha : ScalarAdapted B)
    (h : RootAux.Admissible a γ) (hk : 0 < k) (c : ℝ) (ν : FiniteMeasure ℝ)
    (hu : Paths.PredictableField F.predictable u) :
    ∃ f, Group16Stop.FieldL2 P F S f ∧ Group16Stop.FieldL2 P F S (gField h k u f) ∧
    (∃ η : ℝ, 0 < η ∧ Weighted P F S η f) ∧
    ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
      mildValue S ν c (gField h k u f) (B.vector (input S (gField h k u f))) ω := by
  obtain ⟨η,hη,hl⟩ := choose_rate B c ((constants h).slope k)
  obtain ⟨f,hf,he⟩ := predictable_fixed (P:=P) (F:=F) (S:=S) (η:=η)
    (iterateField B h k c ν u) (fun _ => iterate_weighted ha h hk hu hη)
    _ (Real.toNNReal_lt_one.mpr hl) (fun _ _ => iterate_diff ha h hk hu hη)
  have hg := (hf.gField_mem h hk hu).field hη
  refine ⟨f,hf.field hη,hg,⟨η,hη,hf⟩,?_⟩
  filter_upwards [he,(maps B ha freeRows (scalar_mul F 1) (scalar_mul F c) hg).2] with ω hw hx
  exact hw.trans ((heat_eq S ν ω).add hx)

end SHEUnified.TriHeat
end
