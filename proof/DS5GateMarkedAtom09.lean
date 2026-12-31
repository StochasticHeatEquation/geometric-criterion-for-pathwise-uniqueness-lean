import DS5GateMarkedArray09
import DS5GatePrefix09
import Unified.Local20.SignedStableMass14
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}

def atomic (D : MarkedPRM i P F) (ε ξ γ : ℝ) (u : Paths.Field Ω)
    (z : Ω) : FiniteMeasure (ℝ≥0 × ℝ) :=
  ⟨Mass.marked D ε ξ γ u z,Mass.marked_finite D ε ξ γ u z⟩

theorem actual_impulse (D : MarkedPRM i P F) (he : 0 < ε) (hp : 0 < ξ)
    (hn : 0 ≤ γ) (hl : γ ≤ 1) (ha : spaceBox ⊆ A) (u : Paths.Field Ω) :
    let V := markBox i ε
    let w := impulse A ξ γ u (τ D V) (loc D V) (old D V) (output D ε)
    ∀ᵐ z ∂P, ∀ φ : ℝ → ℝ, ∀ t, sourceTest (atomic D ε ξ γ u) (block 0 t φ) z =
      step (branch D ε) (τ D V) (fun ω => φ (loc D V ω) * w ω) t z := by
  intro V w
  filter_upwards [First.first_at D V] with z hz φ t
  let p := site D V z
  have read : (atomic D ε ξ γ u z).toMeasure =
      ENNReal.ofReal (Box.actualMass D ε ξ γ u z) • Measure.dirac (p.1,p.2.1) := rfl
  rw [sourceTest,read,Box.mass_formula,integral_smul_measure,integral_dirac,smul_eq_mul]
  by_cases hb : z ∈ branch D ε
  · have hx : p.2.1 ∈ A := ha (hz hb.1).1.1.1.2.1
    have hz' : p.2.2 ∈ Marks.band ε := (hz hb.1).1.1.1.2.2
    have ht : 0 < p.1 := (hz hb.1).2.1
    have hm : 0 ≤ Marks.raiseMark i ε p.2.2 - p.2.2 :=
      (Marks.gap_pos i he).le.trans (Marks.raised_bounds i he hz' hb.2).2.2.1
    have hi := (amp_bounds hp.le hn hl (u p.1 z p.2.1).coe_nonneg).1
    change (ENNReal.ofReal (Moments.firstSource i ε (z ∈ present D V)
       p.2.2 (amp ξ γ (u p.1 z p.2.1)))).toReal * _ = _
    rw [Moments.firstSource,ite_eq_left (show z ∈ present D V ∧ Marks.cdf i ε p.2.2 < 1/2 from hb),
      ENNReal.toReal_ofReal (mul_nonneg hi hm),step,indicator_of_mem hb]
    have hw : w z = (Marks.raiseMark i ε p.2.2 - p.2.2) * amp ξ γ (u p.1 z p.2.1) := by
      change _ * Edited.coeff A ξ γ p.2.1 (u p.1 z p.2.1) = _
      rw [amp_eq hx]
      rfl
    rw [hw]
    change _ * block 0 t φ (p.1,p.2.1) = if p.1 ≤ t then φ p.2.1 * _ else 0
    by_cases ht' : p.1 ≤ t
    · simp only [block,indicator,mem_Ioc,ht,ht',and_self,ite_true]
      ring
    simp [block,ht']
  have hneg : ¬(z ∈ present D (markBox i ε) ∧
      Marks.cdf i ε (site D (markBox i ε) z).2.2 < 1/2) := hb
  rw [Moments.firstSource,ite_eq_right hneg]
  simp [step,hb]

theorem unchanged_input {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    {Z : Ω → B} (hz : Measurable[F 0] Z)
    (hp : Past P F θ C τ') (pos : ∀ᵐ z ∂P, z ∈ C → 0 < τ' z)
    (off : ∀ᵐ z ∂P, z ∉ C → θ z = z) : ∀ᵐ z ∂P, Z (θ z) = Z z := by
  let e := embeddingReal B
  have me := measurableEmbedding_embeddingReal B
  have hm : Measurable[F 0] (e ∘ Z) := me.measurable.comp hz
  have he (q : ℚ) := hp 0 _ (hm (measurableSet_Iio (a:=(q:ℝ))))
  filter_upwards [ae_all_iff.mpr he,pos,off] with z hv ht eq
  by_cases h : z ∈ C
  · apply me.injective
    have k (q : ℚ) : e (Z (θ z)) < (q:ℝ) ↔ e (Z z) < (q:ℝ) := hv q h (ht h)
    apply le_antisymm
    · by_contra! h
      obtain ⟨q,hq,hr⟩ := exists_rat_btwn h
      exact hr.not_ge ((k q).mpr hq).le
    by_contra! h
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn h
    exact hr.not_ge ((k q).mp hq).le
  rw [eq h]

#print axioms actual_impulse
#print axioms unchanged_input
end DS5.Gate09
