import Unified.Local20.CapRate

/-! Scalar and Hilbert compensated restrictions on the original PRM. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

theorem vanish (k : Cut) (g : Field) (p : Point) (h : p ∉ {p : Point | p.1 ≤ 1}) :
    lift k g p = 0 :=
  ite_eq_right (fun ht => h ht.2)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut} {f : Ω → Field}

def slice (k : Cut) (f : Ω → Field) :=
  markedSlice (fun ω s y => readField f s ω y) 0 1 (band k)

omit m in
theorem slice_apply (k : Cut) (f : Ω → Field) (ω : Ω) :
    (fun p => slice k f (ω,p)) = lift k (f ω) := by
  funext p
  exact (slice_eq k (f ω) p).symm

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem local_one (a : Index) (k : Cut)
    (h : ∀ᵐ ω ∂P, Measurable (f ω) ∧ Integrable (f ω) slab) :
    LocalOne a P (slice k f) := by
  intro T
  filter_upwards [h] with ω hw
  have hi := (lift_int a k hw.1 hw.2).integrableOn (s := {p : Point | p.1 ≤ T})
  rw [← slice_apply] at hi
  exact hi.hasFiniteIntegral

theorem literal (D : MarkedPRM a P F) (k : Cut)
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

theorem literal_center (D : MarkedPRM a P F) (k : Cut)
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

variable {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {Z : ℝ≥0 → Ω → Conv.Space}

omit m [Countable κ] in
theorem component_apply (d : HilbertBasis κ ℝ Conv.Space) (i : κ) (k : Cut) (f : Ω → Field) (ω : Ω) :
    (fun p => markedSlice (fun w s y => Tail.component d (rawDriver f) i s w y)
      0 1 (band k) (ω,p)) =
    (fun p => ⟪d i,lift k (f ω) p • heatAtom (xy p)⟫_ℝ) := by
  funext p
  rw [slice_eq]
  simp only [markedSlice,Tail.component,rawDriver,xy,heatAtom,Function.comp_apply,Function.uncurry_apply_pair,Real.toNNReal_coe,indicator]
  split <;> simp [real_inner_smul_right,mul_assoc,mul_comm]

theorem vector (p : Tail.Pred F (readField f))
    (h : ∀ᵐ ω ∂P, Measurable (f ω) ∧ Integrable (f ω) slab)
    (j : Tail.Jump d D (rawDriver f) 0 1 (band k) Z) :
    ∀ᵐ ω ∂P, Z 1 ω = mix (D.N ω) xy (lift k (f ω)) - rate a k • mix slab id (f ω) := by
  let G := fun (i : κ) => markedSlice (fun w s y => Tail.component d (rawDriver f) i s w y)
      0 1 (band k)
  have hl (i) : LocalOne a P (G i) := by
    intro T
    filter_upwards [h] with ω hw
    have hi := mix_int xy_meas (lift_int a k hw.1 hw.2)
    have hj := (hi.const_inner (𝕜 := ℝ) (d i)).integrableOn (s := {z : Point | z.1 ≤ T})
    rw [← component_apply d i k f ω] at hj
    exact hj.hasFiniteIntegral
  have he (i) := (j.2.2 i).isIntegral.unique
    ((D.canonical_iff (G i) _).mp (D.converges_one (j.2.2 i).predictable (hl i)))
  filter_upwards [ae_all_iff.mpr he,h,(literal D k p h).2] with ω hω hw hi
  have heq : rate a k • mix slab id (f ω) = mix (intensity a) xy (lift k (f ω)) := by
    unfold mix
    rw [← lift_integral (f := fun z => f ω z • heatAtom (id z)) a k (hw.1.smul (heatAtom_meas.comp measurable_id))
      (mix_int measurable_id hw.2)]
    congr 1
    funext z
    simp only [lift,id_eq]
    split <;> simp [mul_smul]
  rw [heq]
  apply d.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,
    mix,mix,← integral_inner (mix_int xy_meas hi.1),
    ← integral_inner (mix_int xy_meas (lift_int a k hw.1 hw.2))]
  refine (hω i 1).trans ?_
  change raw a (D.N ω) (fun z => G i (ω,z)) 1 = _
  unfold raw G
  rw [component_apply]
  have hz (z : Point) (hz : z ∉ {p : Point | p.1 ≤ 1}) :
      ⟪d i,lift k (f ω) z • heatAtom (xy z)⟫_ℝ = 0 := by simp [vanish k _ z hz]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]


end Unified.Local20.Cap
