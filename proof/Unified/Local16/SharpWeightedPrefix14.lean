import Unified.Local16.SharpWeightedPhysicalKernel14
import Unified.Theory15.MildAfterCutActual
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {s δ : ℝ≥0} {D a γ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def weightedField (X : Paths.Process Ω) (u : Paths.Field Ω) (r s : ℝ≥0)
    (a γ D : ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  exactWeight D p * (field u r s a γ p.1.toNNReal ω p.2 : ℝ) / initial X r s a γ D ω

theorem physical_prefix (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (a γ : ℝ)
    (M : ℝ≥0 → Ω → E r (time r s δ)) (ω : Ω)
    (hpre : Prefix r (time r s δ) X u M ω) {q : ℝ≥0} (hq : q ≤ δ) :
    ⇑(initialTerm r hs hD a γ X ω + (initial X r s a γ D ω)⁻¹ •
      physicalOp r hs hD (k a γ) (M (time r s q) ω)) =ᵐ[slab 0 q]
      weightedField X u r s a γ D ω := by
  have hT := (time_strict r hs).monotone hq
  have hsub := subregion (r:=0) hq
  let A := physicalOp r hs hD (k a γ)
  let b := (initial X r s a γ D ω)⁻¹
  let f := start r (time r s δ) (X r ω)
  let g := M (time r s q) ω
  have he : initialTerm r hs hD a γ X ω + b • A g = b • A (f+g) := by
    rw [initialTerm, map_add,smul_add]
  rw [show initialTerm r hs hD a γ X ω + _ = b • A (f+g) from he]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul b (A (f+g))),
    ae_restrict_of_ae_restrict_of_subset hsub (physicalOp_ae r hs hD (k a γ) (f+g)),
    (affine_qmp r hs q).ae (ae_restrict_of_ae_restrict_of_subset (subregion (r:=r) hT)
      (Lp.coeFn_add f g)),
    (affine_qmp r hs q).ae (ae_restrict_of_ae_restrict_of_subset (subregion (r:=r) hT)
      (start_ae r (time r s δ) (X r ω))),
    (affine_qmp r hs q).ae (hpre _ hT),
    ae_restrict_mem (measurable_region 0 q)] with p hsm hA hadd hf hpre' hp
  have htime : (affineTime r s p.1).toNNReal = time r s p.1.toNNReal := by
    apply NNReal.eq
    unfold affineTime time
    push_cast
    rw [Real.coe_toNNReal _ (add_nonneg r.coe_nonneg (mul_nonneg s.coe_nonneg hp.1.1.le)),Real.coe_toNNReal _ hp.1.1.le]
  rw [hsm,Pi.smul_apply,smul_eq_mul,hA,hadd,Pi.add_apply]
  change b * (scale s (k a γ) * exactWeight D p * (f (affinePlane r s p) + g (affinePlane r s p))) = _
  rw [hf]
  change b * (scale s (k a γ) * exactWeight D p *
    ((∫ z, heatKernel ((affinePlane r s p).1-r) ((affinePlane r s p).2-z) ∂(X r ω : Measure ℝ)) +
      g (affinePlane r s p))) = _
  rw [← hpre']
  change b * (scale s (k a γ) * exactWeight D p *
      (u (affineTime r s p.1).toNNReal ω (space s p.2) : ℝ)) = _
  rw [htime,weightedField,field_eq u r hs]
  dsimp only [b]
  ring

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.physical_prefix
