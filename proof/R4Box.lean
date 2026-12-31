import R4White
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group11.Source (Z)
open SHEUnified.Group22.PathReader (leftDensity)
variable {s h : ℝ≥0} {A : Set Ω} {z z' : Ω → Strong.Cad}

theorem read_order (s : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (hz : Adapted F (Strong.track z)) (hz' : Adapted F (Strong.track z'))
    (hl : Paths.RepresentsLeft P (Strong.track z) (leftDensity (Strong.track z)))
    (hl' : Paths.RepresentsLeft P (Strong.track z') (leftDensity (Strong.track z')))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Order s z z' ω) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ω ∈ A →
      read s h k x z t.toNNReal ω ≤ᵐ[volume] read s h k x z' t.toNNReal ω :=
  Measure.ae_ae_of_ae_prod ((path_left (view_cad s hh k x z) (view_cad s hh k x z')
    (read_pred s hh k x hz) (read_left s hh k x hz hl) (read_left s hh k x hz' hl')
    (zoom_order hh k x (X:=cut s z) (Y:=cut s z') ho)).mono fun _ h₀ => h₀.2)

theorem on_box {p : Z → Prop} (mp : MeasurableSet {z | p z})
    (hp : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ∀ᵐ y ∂volume, p (t.toNNReal,y)) :
    ∀ᵐ z ∂boxLaw, p z := by
  have he : ∀ᵐ z ∂area, p z := by
    rw [area,ae_map_iff stamp_meas.aemeasurable mp]
    have hsub : volume.restrict normalized ≤
        (volume.restrict (Ioc (0:ℝ) 1)).prod (volume : Measure ℝ) := by
      rw [Measure.restrict_prod_eq_prod_univ,Measure.volume_eq_prod]
      apply Measure.restrict_mono_set
      exact fun z hz => ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,mem_univ _⟩
    apply ae_mono hsub
    exact (Measure.ae_prod_iff_ae_ae (stamp_meas mp)).mpr hp
  rw [ae_iff] at he ⊢
  rw [boxLaw,smul_apply,smul_eq_mul,he,mul_zero]

end DotCM.Fields
#check @DotCM.Fields.read_order
#print axioms DotCM.Fields.read_order
#check @DotCM.Fields.on_box
#print axioms DotCM.Fields.on_box
