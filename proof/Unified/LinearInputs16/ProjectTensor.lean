import Unified.LinearInputs16.ProjectScalar

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

abbrev VSpatial := SpatialLp Space

def read (x : Space) : VSpatial →L[ℝ] Spatial :=
  (innerSL ℝ x).compLpL 2 volume

def embed (x : Space) : Spatial →L[ℝ] VSpatial :=
  (ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 2 volume

theorem read_ae (x:Space) (X:VSpatial) :
    read x X =ᵐ[volume] fun y => ⟪x,X y⟫ := by
  exact ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x) X

theorem embed_ae (x:Space) (f:Spatial) :
    embed x f =ᵐ[volume] fun y => f y • x := by
  exact ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ x) f

theorem read_embed (x y : Space) (f : Spatial) :
    read x (embed y f) = ⟪x,y⟫ • f := by
  apply Lp.ext
  filter_upwards [read_ae x (embed y f),embed_ae y f,Lp.coeFn_smul ⟪x,y⟫ f] with z ha hb hc
  rw [ha,hb,hc,inner_smul_right]
  change f z * ⟪x,y⟫ = ⟪x,y⟫ * f z
  ring

theorem spatial_sq_vec (X : VSpatial) :
    (∫⁻ y, ‖X y‖ₑ ^ 2) = ‖X‖ₑ ^ 2 := by
  rw [← lp_sq (Lp.stronglyMeasurable X).aestronglyMeasurable,Lp.eNorm_def]

theorem embed_norm (i : Conv.indices) (f : Spatial) :
    ‖embed (Conv.basis i) f‖ = ‖f‖ := by
  have he : ‖embed (Conv.basis i) f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
    rw [← spatial_sq_vec,← spatial_sq]
    apply lintegral_congr_ae
    filter_upwards [embed_ae (Conv.basis i) f] with z hz
    rw [hz,eNorm_smul]
    have hnorm : ‖Conv.basis i‖ = 1 := Conv.basis.orthonormal.norm_eq_one i
    simp [← ofReal_norm,hnorm]
  have he' := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_pow,toReal_enorm] at he'
  nlinarith [norm_nonneg (embed (Conv.basis i) f),norm_nonneg f]

def embIso (i : Conv.indices) : Spatial →ₗᵢ[ℝ] VSpatial :=
  ⟨(embed (Conv.basis i)).toLinearMap,embed_norm i⟩

theorem orthogonal : OrthogonalFamily ℝ (fun _ : Conv.indices => Spatial) embIso := by
  intro i j hij f g
  change ⟪embed (Conv.basis i) f,embed (Conv.basis j) g⟫ = 0
  rw [L2.inner_def]
  have he : (fun z => ⟪embed (Conv.basis i) f z,embed (Conv.basis j) g z⟫) =ᵐ[volume] fun _ => (0:ℝ) := by
    filter_upwards [embed_ae (Conv.basis i) f,embed_ae (Conv.basis j) g] with z hf hg
    rw [hf,hg,inner_smul_left,inner_smul_right,Conv.basis.orthonormal.inner_eq_zero hij]
    simp
  rw [integral_congr_ae he,integral_zero]

theorem read_parseval_en (X : VSpatial) :
    ‖X‖ₑ ^ 2 = ∑' i : Conv.indices, ‖read (Conv.basis i) X‖ₑ ^ 2 := by
  rw [← spatial_sq_vec]
  have he (i : Conv.indices) : ‖read (Conv.basis i) X‖ₑ ^ 2 =
      ∫⁻ y, ‖⟪Conv.basis i,X y⟫‖ₑ ^ 2 := by
    rw [← spatial_sq]
    apply lintegral_congr_ae
    filter_upwards [read_ae (Conv.basis i) X] with y hy
    rw [hy]
  simp only [he]
  have hm (i : Conv.indices) : Measurable (fun y => ‖⟪Conv.basis i,X y⟫‖ₑ ^ 2) :=
    (((show Continuous (fun x : Space => ⟪Conv.basis i,x⟫) by fun_prop).measurable.comp
      (Lp.stronglyMeasurable X).measurable).eNorm.pow_const (2:ℕ))
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  exact lintegral_congr fun y => Theory10.parseval_en Conv.basis (X y)

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.orthogonal
#print axioms Unified.LinearInputs16.Project.read_parseval_en
