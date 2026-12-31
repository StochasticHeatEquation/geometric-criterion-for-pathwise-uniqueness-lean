import Unified.Local16.SharpWeightedPhysicalOp14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {s δ : ℝ≥0} {D : ℝ}

/-- The actual weighted kernel is represented by the pullback of the original physical atom. -/
def kernelC (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (k : ℝ)
    (v : ℝ≥0) (z : ℝ) : E 0 δ :=
  if v ≤ δ then (Real.sqrt (s:ℝ) / (scale s k * exactWeight D (v,z))) •
    physicalOp r hs hD k (atom r (time r s δ) (time r s v) (space s z))
  else 0

theorem kernelC_ae (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (k : ℝ)
    {v : ℝ≥0} (hv : v ≤ δ) (z : ℝ) :
    ⇑(kernelC r hs hD k v z) =ᵐ[slab 0 δ] exactKernel D v z := by
  rw [kernelC,if_pos hv]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (s:ℝ)/(scale s k * exactWeight D (v,z)))
    (physicalOp r hs hD k (atom r (time r s δ) (time r s v) (space s z))),
    physicalOp_ae r hs hD k (atom r (time r s δ) (time r s v) (space s z)),
    (affine_qmp r hs δ).ae (atom_ae r (time r s δ) (time r s v) (space s z)),
    ae_restrict_mem (measurable_region 0 δ)] with p hsm hA hb hp
  have hsR : 0 < (s:ℝ) := hs
  have he : affineTime r s p.1 - (time r s v : ℝ) = (s:ℝ)*(p.1-v) := by
    unfold affineTime time
    push_cast
    ring
  have he' : space s p.2 - space s z = space s (p.2-z) := by unfold space; ring
  rw [hsm,Pi.smul_apply,smul_eq_mul,hA,hb]
  change _ * (scale s k * exactWeight D p *
      bracket (time r s δ) (time r s v) (space s z) (affineTime r s p.1,space s p.2)) = _
  by_cases ht : (v:ℝ) < p.1
  · have h1 : (time r s v : ℝ) < affineTime r s p.1 := by
      rw [← sub_pos,he]; positivity
    have h2 : affineTime r s p.1 < (time r s δ : ℝ) := by
      unfold affineTime time
      push_cast
      exact add_lt_add_right (mul_lt_mul_of_pos_left hp.1.2 hsR) _
    rw [bracket,if_pos ⟨h1,h2⟩,he,he',exactKernel,heat_scale_all hs (sub_pos.mpr ht)]
    have hw : 0 < exactWeight D (v,z) := heatKernel_pos (by linarith [show (v:ℝ) ≤ δ from hv]) _
    change _ = _ / exactWeight D (v,z)
    field_simp [(scale_pos hs k).ne',hw.ne']
  · have h1 : affineTime r s p.1 ≤ (time r s v : ℝ) := by
      rw [← sub_nonpos,he]
      exact mul_nonpos_of_nonneg_of_nonpos hsR.le (sub_nonpos.mpr (le_of_not_gt ht))
    have h0 : ¬ 0 < p.1-(v:ℝ) := by linarith
    simp [bracket,not_lt.mpr h1,exactKernel,heatKernel,h0]

theorem kernelC_bound (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hd : δ ≤ 1) (k : ℝ) {v : ℝ≥0} (hv : v ≤ δ) (z : ℝ) :
    ‖kernelC r hs hD k v z‖^2 ≤ sharpC := by
  obtain ⟨g,hg,hb⟩ := exact_kernel_H hD hD' hv hd z
  have he : kernelC r hs hD k v z = g := Lp.ext ((kernelC_ae r hs hD k hv z).trans hg.symm)
  simpa only [he] using hb

def initialTerm (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (a γ : ℝ) (X : Paths.Process Ω) (ω : Ω) : E 0 δ :=
  (initial X r s a γ D ω)⁻¹ • physicalOp r hs hD (k a γ)
    (start r (time r s δ) (X r ω))

theorem initialTerm_ae (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (a γ : ℝ) (X : Paths.Process Ω) (ω : Ω) :
    ⇑(initialTerm r hs hD a γ X ω) =ᵐ[slab 0 δ] initialN (Y X r s a γ 0 ω) D := by
  filter_upwards [Lp.coeFn_smul (initial X r s a γ D ω)⁻¹
    (physicalOp r hs hD (k a γ) (start r (time r s δ) (X r ω))),
    physical_initial_ae r hs hD a γ (X r ω)] with p hsm hi
  change _ = initialN _ _ _
  rw [initialTerm] at *
  rw [hsm,Pi.smul_apply,smul_eq_mul,hi,initialN,normalizer_eq hs X r a γ D ω]
  have hY : Y X r s a γ 0 ω = rescaleMeasure s a γ (X r ω) := by simp [Y,time]
  rw [hY]
  ring

theorem initialTerm_bound (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hd : δ ≤ 1) (a γ : ℝ) (X : Paths.Process Ω) (ω : Ω) :
    ‖initialTerm r hs hD a γ X ω‖^2 ≤ sharpC := by
  obtain ⟨g,hg,hb⟩ := exact_initial_H (Y X r s a γ 0 ω) hD hD' hd
  have he : initialTerm r hs hD a γ X ω = g := Lp.ext ((initialTerm_ae r hs hD a γ X ω).trans hg.symm)
  simpa only [he] using hb

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.kernelC_ae
#print axioms SHEG14.SharpWeighted.kernelC_bound
#print axioms SHEG14.SharpWeighted.initialTerm_ae
#print axioms SHEG14.SharpWeighted.initialTerm_bound
