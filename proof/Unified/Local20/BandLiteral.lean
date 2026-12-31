import Unified.Local20.BandRate

/-! In a retained band the canonical compensated integral equals the
literal difference of two pathwise integrals. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

theorem vanish (k : ℕ) (g : Field) (p : Point) (h : p ∉ {p : Point | p.1 ≤ 1}) :
    lift k g p = 0 :=
  ite_eq_right (fun ht => h ht.2)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : ℕ} {f : Ω → Field}

def slice (k : ℕ) (f : Ω → Field) :=
  markedSlice (fun ω s y => readField f s ω y) 0 1 (band k)

omit m in
theorem slice_apply (k : ℕ) (f : Ω → Field) (ω : Ω) :
    (fun p => slice k f (ω,p)) = lift k (f ω) := by
  funext p
  exact (slice_eq k (f ω) p).symm

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem local_one (a : Index) (k : ℕ)
    (h : ∀ᵐ ω ∂P, Measurable (f ω) ∧ Integrable (f ω) slab) :
    LocalOne a P (slice k f) := by
  intro T
  filter_upwards [h] with ω hw
  have hi := (lift_int a k hw.1 hw.2).integrableOn (s := {p : Point | p.1 ≤ T})
  rw [← slice_apply] at hi
  exact hi.hasFiniteIntegral

theorem literal (D : MarkedPRM a P F) (k : ℕ)
    (p : Tail.Pred F (readField f))
    (h : ∀ᵐ ω ∂P, Measurable (f ω) ∧ Integrable (f ω) slab) :
    Compensated D (slice k f) (D.value (slice k f)) ∧
    ∀ᵐ ω ∂P, Integrable (lift k (f ω)) (D.N ω) ∧
      D.value (slice k f) 1 ω =
        (∫ z, lift k (f ω) z ∂D.N ω) - rate a k * ∫ z, f ω z ∂slab := by
  have hp : MarkedPredictable F (slice k f) := markedSlice_pred (H := fun ω s z => readField f s ω z) p (band_meas k) 0 1
  have hl := local_one a k h
  refine ⟨(compensated_iff hp).mpr ⟨hl.localCost,
    (D.canonical_iff _ _).mp (D.converges_one hp hl)⟩,?_⟩
  filter_upwards [D.integrable_N hp hl 1,h] with ω hw hω
  rw [slice_apply] at hw
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (fun z hz => Classical.byContradiction fun hn => hz (vanish k (f ω) z hn))).mp hw,?_⟩
  rw [MarkedPRM.value,raw,slice_apply,setIntegral_eq_integral_of_forall_compl_eq_zero
    (vanish k (f ω)),setIntegral_eq_integral_of_forall_compl_eq_zero (vanish k (f ω)),
    lift_integral a k hω.1 hω.2,smul_eq_mul]

theorem literal_center (D : MarkedPRM a P F) (k : ℕ)
    (p : Tail.Pred F (readField f))
    (h : ∀ᵐ ω ∂P, Measurable (f ω) ∧ Integrable (f ω) slab)
    (hc : (∫⁻ ω, Tail.clock a.val 0 1 (readField f) ω ^ (1/a.val) ∂P) < ∞) :
    Integrable (D.value (slice k f) 1) P ∧ (∫ ω, D.value (slice k f) 1 ω ∂P) = 0 := by
  have h' : (∫⁻ ω, amplitudeClock a (fun ω s z => readField f s ω z) 0 1 ω ^
      (1/a.val) ∂P) < ∞ := by
    simp only [amplitudeClock_eq]
    exact hc
  simpa only [Measure.restrict_univ] using compensated_center
    (H := fun ω s z => readField f s ω z) p (literal D k p h).1 h'
    (G := univ) MeasurableSet.univ

end Unified.Local20.Band

#check Unified.Local20.Band.literal
#print axioms Unified.Local20.Band.literal
#print axioms Unified.Local20.Band.literal_center
