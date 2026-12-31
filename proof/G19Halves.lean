import G19Rate
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

variable {V : ι → Window a} {C : Window a} {T : Set (Counts ι)} {S : Set Ω}
    {t : ℝ≥0} {Y Z : Ω → Counts ι} {ε : ℝ}

theorem hitLaw_eq (P : Measure Ω) (S : Set Ω) (hY : Measurable Y) (hT : MeasurableSet T) :
    hitLaw P S Y T = P.real (Y ⁻¹' T ∩ S) := by
  rw [hitLaw,flag_eq,integral_indicator_const _ (hY hT),smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply (hY hT)]
  rfl

theorem CloseLaw.change {Y' Z' : Ω → Counts ι} (h : CloseLaw P S Y Z ε)
    (hY : Y' =ᵐ[P] Y) (hZ : Z' =ᵐ[P] Z) :
    CloseLaw P S Y' Z' ε := by
  have eq {X X' : Ω → Counts ι} (he : X' =ᵐ[P] X) (T) :
      hitLaw P S X' T = hitLaw P S X T :=
    integral_congr_ae (ae_restrict_of_ae (he.mono fun _ e => congrArg (flag T) e))
  intro T hT
  rw [eq hY,eq hZ]
  exact h T hT

theorem CloseLaw.grow_step [F.IsComplete P] (h : CloseLaw P S Y Z ε)
    (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (g : Guards r s C V) (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1)
    (hS : MeasurableSet[F t] S) (hY : Measurable[F t] Y) (hZ : Measurable[F t] Z) :
    CloseLaw P S (Y + tally (scaledSum D B r s) V) (Z + tally D.N V)
      (ε + 32*((intensity a).real C.carrier)^2) := by
  intro T hT
  have d (w) : D.N w (⋃ i, (V i).carrier) ≤ D.N w C.carrier + B.N w C.carrier :=
    (measure_mono (iUnion_subset g.inside)).trans le_self_add
  have p := sum_paid D B un
  have q := input_paid D
  by_cases hsmall : (intensity a).real C.carrier ≤ 1
  · have v := evolve_contraction h (g.rate.trans hsmall) hT
    have x := approx_step p pair g ht (g.dom un D B) hS hY hT
    have z := approx_step q pair g ht d hS hZ hT
    rw [abs_le] at x z v ⊢
    constructor <;> linarith
  rw [hitLaw_eq _ _ ((hY.mono (F.le t) le_rfl).add (p.tally_meas V)) hT,
    hitLaw_eq _ _ ((hZ.mono (F.le t) le_rfl).add (q.tally_meas V)) hT]
  have he := (abs_nonneg _).trans (h T hT)
  have h1 : 1 ≤ ε + 32 * ((intensity a).real C.carrier)^2 := by nlinarith
  apply le_trans _ h1
  rw [abs_le]
  exact ⟨by linarith [show 0 ≤ P.real ((Y + tally (scaledSum D B r s) V) ⁻¹' T ∩ S)
                        from measureReal_nonneg,show P.real ((Z + tally D.N V) ⁻¹' T ∩ S) ≤ 1
                        from measureReal_le_one],
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

def earlier (t : ℝ≥0) (C : Window a) := wcut C _ (measurable_fst (show MeasurableSet (Iic t) from measurableSet_Iic))
def later (t : ℝ≥0) (C : Window a) := wcut C _ (measurable_fst (show MeasurableSet (Ioi t) from measurableSet_Ioi))

theorem cut_mass {N : Measure Point} (t : ℝ≥0) (hc : N C.carrier ≠ ∞) :
    N.real C.carrier = N.real (earlier t C).carrier + N.real (later t C).carrier := by
  have hu : (earlier t C).carrier ∪ (later t C).carrier = C.carrier := by
    ext p
    exact ⟨by rintro (h|h) <;> exact h.1,fun h =>
      (le_or_gt p.1 t).elim (fun l => Or.inl ⟨h,l⟩) (fun r => Or.inr ⟨h,r⟩)⟩
  have hd : Disjoint (earlier t C).carrier (later t C).carrier :=
    disjoint_left.mpr fun q h k => not_lt.mpr (show q.1 ≤ t from h.2) k.2
  exact (congrArg N.real hu.symm).trans (measureReal_union hd (later t C).measurable
    (ne_top_of_le_ne_top hc (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top hc (measure_mono inter_subset_left)))

theorem cut_tally (p : Paid P F a M) (V : ι → Window a) (t : ℝ≥0) :
    tally M V =ᵐ[P] tally M (earlier t ∘ V) + tally M (later t ∘ V) := by
  filter_upwards [ae_all_iff.mpr fun i => p.finite (V i)] with w hw
  exact funext fun i => cut_mass t (hw i)

theorem half_window (C : Window a) :
    ∃ t : ℝ≥0, (intensity a).real (earlier t C).carrier = (intensity a).real C.carrier / 2 ∧
      (intensity a).real (later t C).carrier = (intensity a).real C.carrier / 2 := by
  have h : ∃ t : ℝ≥0, clockMass a C.carrier t = intensity a C.carrier / 2 := by
    by_cases z : intensity a C.carrier = 0
    · exact ⟨0,by rw [clockMass_zero,z,ENNReal.zero_div]⟩
    exact clockMass_hits C.finite (ENNReal.half_lt_self z C.finite)
  obtain ⟨t,ht⟩ := h
  have h1 : (intensity a).real (earlier t C).carrier = (intensity a).real C.carrier / 2 := by
    unfold clockMass at ht
    rw [inter_comm] at ht
    rw [measureReal_def,measureReal_def,earlier,wcut]
    simpa [Set.preimage,Iic] using congrArg ENNReal.toReal ht
  exact ⟨t,h1,by linarith [cut_mass t C.finite]⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.hitLaw_eq
#print axioms SHEUnified.Group19.Triangle.hitLaw_eq
#check @SHEUnified.Group19.Triangle.CloseLaw.change
#print axioms SHEUnified.Group19.Triangle.CloseLaw.change
#check @SHEUnified.Group19.Triangle.CloseLaw.grow_step
#print axioms SHEUnified.Group19.Triangle.CloseLaw.grow_step
#check @SHEUnified.Group19.Triangle.earlier
#print axioms SHEUnified.Group19.Triangle.earlier
#check @SHEUnified.Group19.Triangle.later
#print axioms SHEUnified.Group19.Triangle.later
#check @SHEUnified.Group19.Triangle.cut_mass
#print axioms SHEUnified.Group19.Triangle.cut_mass
#check @SHEUnified.Group19.Triangle.cut_tally
#print axioms SHEUnified.Group19.Triangle.cut_tally
#check @SHEUnified.Group19.Triangle.half_window
#print axioms SHEUnified.Group19.Triangle.half_window

