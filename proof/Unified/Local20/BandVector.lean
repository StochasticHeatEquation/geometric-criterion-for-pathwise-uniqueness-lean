import Unified.Local20.BandLiteral

/-! Reconstruct the pathwise finite-band convolution in the unweighted
Hilbert space from compensated scalar coordinates. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

def heatAtom : Plane → Conv.Space :=
  Function.uncurry (Conv.atom 1) ∘ fun x : Plane => (x.1.toNNReal,x.2)

theorem heatAtom_meas : Measurable heatAtom :=
  by
    have h : Measurable (fun x : Plane => (x.1.toNNReal,x.2)) :=
      measurable_fst.real_toNNReal.prodMk measurable_snd
    exact (Conv.measurable_atom 1).comp h

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {x : T → Plane} {g : T → ℝ}

def mix (μ : Measure T) (x : T → Plane) (g : T → ℝ) :=
  ∫ z, g z • heatAtom (x z) ∂μ

theorem mix_int (hx : Measurable x) (hg : Integrable g μ) :
    Integrable (fun z => g z • heatAtom (x z)) μ := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd 1
  refine (hg.norm.mul_const C).mono'
    (hg.aestronglyMeasurable.smul (heatAtom_meas.comp hx).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : ℕ} {f : Ω → Field}
variable {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {Z : ℝ≥0 → Ω → Conv.Space}

omit m [Countable κ] in
theorem component_apply (d : HilbertBasis κ ℝ Conv.Space) (i : κ) (k : ℕ) (f : Ω → Field) (ω : Ω) :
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

end Unified.Local20.Band

#check Unified.Local20.Band.vector
#print axioms Unified.Local20.Band.component_apply
#print axioms Unified.Local20.Band.vector
