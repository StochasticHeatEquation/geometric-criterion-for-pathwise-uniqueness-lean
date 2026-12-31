import N5RawArray
import Group21.RawRecord

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
open SHEUnified.K2 SHEUnified.K2.FilteredPlane SHEClosed.Actual.PathSpace.Group08

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {k d : ℕ} (D : Raw P F k)

theorem raw_box_identity (i : Sheet .all) :
    (planeBox i).carrier = Raw.box i.1 := by
  have hs : 0 ≤ (i.1.1.1:ℝ) := by exact_mod_cast i.2.1
  have ht : (i.1.1.1:ℝ) ≤ i.1.1.2 := by exact_mod_cast i.2.2.1.le
  simp only [planeBox, Raw.box, startQ, stopQ, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans ht)]

/-- All entries agree on the same event, including overlapping boxes. -/
theorem raw_sheet_exact : rawArray D .all =ᵐ[P] D.sheet := by
  filter_upwards [D.simultaneous] with ω hw
  funext i
  rw [← D.slot_sheet ω i, hw i, rawArray, centered, raw_box_identity,
    one_div, div_eq_mul_inv, mul_comm]

/-- The actual recorded array is defined by integration against D.N. -/
theorem raw_array_exact : packWhite ∘ rawArray D .all =ᵐ[P] D.array := by
  filter_upwards [raw_sheet_exact D] with ω hw
  exact congrArg packWhite hw

variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {j : ℕ → ℕ} (B : ∀ n, Raw (Pn n) (Fn n) (j n)) (hj : Tendsto j atTop atTop)

theorem white_sheet_exact : whiteArray W .all = whiteSheet W := rfl

include hj in
theorem native_array_marginal :
    TendstoInDistribution (fun n => (B n).array) atTop (packWhite ∘ whiteSheet W) Pn P ∧
    TightRV Pn (fun n => (B n).array) := by
  have h := (native_noise_array_marginal W B hj .all).1.continuous_comp packWhite_cont
  have he : TendstoInDistribution (fun n => (B n).array) atTop
      (packWhite ∘ whiteSheet W) Pn P :=
    h.congr (fun n => raw_array_exact (B n)) (.refl _ _)
  exact ⟨he,tight_of_distribution he⟩

include hj in
theorem native_array_fdd (p : Fin d → ℕ) :
    TendstoInDistribution (fun n ω i => (B n).array ω (p i)) atTop
      (fun ω i => packWhite (whiteSheet W ω) (p i)) Pn P :=
  (native_array_marginal W B hj).1.continuous_comp
    (show Continuous (fun x : ArrayR => fun i => x (p i)) from
      continuous_pi fun i => continuous_apply (p i))

/- Take all the fields on the ordinary augmentation of the count past of
the same finite input. The conclusion uses its original array, without
moving the inputs to a different probability space or changing the counts. -/
include hj in
theorem natural_predictable_driver [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous]
    (v : ∀ n, Fin d → Paths.Field (Ωn n))
    (hp : ∀ n i, Paths.PredictableField (B n).natural.predictable (v n i))
    (hv : ∀ n i, ∀ᵐ ω ∂Pn n, Valid (slices (v n i) ω))
    (ht : ∀ i, TightRV Pn (fun n ω => path (v n i) ω)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (fieldVector (v (φ n)) ω, (B (φ n)).array ω)) atTop
        (fun ω => (fields q ω,packWhite (whiteSheet R ω)))
        (fun n => Pn (φ n)) (law q) := by
  have ht' : TightRV Pn (fun n => fieldVector (v n)) := tight_countable fun i => ht i
  obtain ⟨φ,q,hy,R,hφ,he,ha,hr,hl⟩ :=
    native_predictable_driver W (fun n => (B n).onNatural) hj v hp hv ht'
  let f : Vec d × Sheets → Vec d × ArrayR := fun z => (z.1,packWhite z.2)
  have hf : Continuous f := continuous_fst.prodMk (packWhite_cont.comp continuous_snd)
  refine ⟨φ,q,hy,R,hφ,he,ha,hr,?_⟩
  refine (hl.continuous_comp hf).congr ?_ (.refl _ _)
  intro n
  filter_upwards [raw_array_exact (B (φ n))] with ω hω
  exact Prod.ext rfl hω

section StableOutput
open Unified.Stable

/- The original stable input has its own marked count channel. This section
does not add a marked input to any Gaussian theorem above. -/
variable {a : Index} [F.IsComplete P] [∀ n, (Fn n).IsComplete (Pn n)]
    (M : MarkedPRM a P F) (C : ∀ n, MarkedPRM a (Pn n) (Fn n)) (hk : ∀ n, 0 < j n)

include hj in
theorem stable_record_marginal :
    TendstoInDistribution (fun n => pack ∘ stableFinite (C n) (hk n) .all)
      atTop (pack ∘ fullArray M .all) Pn P ∧
    TightRV Pn (fun n => pack ∘ stableFinite (C n) (hk n) .all) := by
  have h := (stable_noise_array_marginal M C hk hj .all).1.continuous_comp pack_cont
  exact ⟨h,tight_of_distribution h⟩

include hj in
theorem stable_predictable_driver
    (v : ∀ n, Fin d → Paths.Field (Ωn n))
    (hp : ∀ n i, Paths.PredictableField (Fn n).predictable (v n i))
    (hv : ∀ n i, ∀ᵐ ω ∂Pn n, Valid (slices (v n i) ω))
    (ht : ∀ i, TightRV Pn (fun n ω => path (v n i) ω)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : MarkedPRM a (law q) (markFil M hy (fields_meas q))),
      StrictMono φ ∧ R.N = M.N ∘ old q ∧ (∀ A, R.count A = M.count A ∘ old q) ∧
      (∀ c, fullArray M c ∘ old q =ᵐ[law q] fullArray R c) ∧
      Represents (law q) (fields q) (markFil M hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (fieldVector (v (φ n)) ω,
          pack (stableFinite (C (φ n)) (hk (φ n)) .all ω))) atTop
        (fun ω => (fields q ω,pack (fullArray R .all ω)))
        (fun n => Pn (φ n)) (law q) := by
  have ht' : TightRV Pn (fun n => fieldVector (v n)) := tight_countable fun i => ht i
  have hm : ∀ n, Measurable (fieldVector (v n)) := fun n =>
    measurable_pi_iff.mpr fun i => path_meas (P := Pn n) (hp n i) (path_rep (hv n i))
  obtain ⟨φ,q,hy,R,hφ,he,hc,ha,hr,hl⟩ :=
    stable_driver_limit M C hk hj hm ht' (fun n => fieldVector_past (hp n) (hv n))
  let f : Vec d × JointData → Vec d × ArrayR := fun z => (z.1,pack z.2)
  have hf : Continuous f := continuous_fst.prodMk (pack_cont.comp continuous_snd)
  exact ⟨φ,q,hy,R,hφ,he,hc,ha,hr,hl.continuous_comp hf⟩

end StableOutput

end Group17.Noise
end

#check Group17.Noise.native_array_marginal
#check Group17.Noise.native_array_fdd
#check Group17.Noise.natural_predictable_driver
#print axioms Group17.Noise.raw_box_identity
#print axioms Group17.Noise.raw_sheet_exact
#print axioms Group17.Noise.raw_array_exact
#print axioms Group17.Noise.white_sheet_exact
#print axioms Group17.Noise.native_array_marginal
#print axioms Group17.Noise.native_array_fdd
#print axioms Group17.Noise.natural_predictable_driver
#check Group17.Noise.stable_record_marginal
#check Group17.Noise.stable_predictable_driver
#print axioms Group17.Noise.stable_record_marginal
#print axioms Group17.Noise.stable_predictable_driver
