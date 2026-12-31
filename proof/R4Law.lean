import R4Left
import R4Pair
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader
variable {E : Type*} [MeasurableSpace E] {ρ : Measure E} {s h : ℝ≥0} {k x : ℝ}
    {Z : Ω → E} {z : E → Strong.Cad}

theorem left_law (mZ : Measurable Z) (mz : Measurable z)
    (hl : Paths.RepresentsLeft P (Strong.track (z ∘ Z)) (leftDensity (Strong.track (z ∘ Z)))) :
    Paths.RepresentsLeft (P.map Z) (Strong.track z) (leftDensity (Strong.track z)) := by
  let tm := volume.restrict (Ioi (0:ℝ))
  let g : Ω × ℝ → E × ℝ := Prod.map Z id
  have mg : MeasurePreserving g (P.prod tm) ((P.map Z).prod tm) :=
    ⟨mZ.prodMap measurable_id, by
      unfold g
      rw [← Measure.map_prod_map P tm mZ measurable_id,Measure.map_id]⟩
  have hl' : ∀ᵐ p ∂(P.map Z).prod tm, (lim p.2.toNNReal (z p.1)).toMeasure =
      Paths.densityMeasure (fromPath p.2.toNNReal (z p.1).val) := by
    rw [← mg.map_eq,ae_map_iff mg.measurable.aemeasurable (left_meas mz)]
    filter_upwards [hl, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))] with p hp ht
    change (lim p.2.toNNReal (z (Z p.1))).toMeasure = _
    rw [lim,ite_eq_left (Real.toNNReal_pos.mpr ht)]
    exact hp
  filter_upwards [hl',Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))] with p hp ht
  rw [lim,ite_eq_left (Real.toNNReal_pos.mpr ht)] at hp
  exact hp

theorem left_pull (mZ : QuasiMeasurePreserving Z P ρ)
    (hl : Paths.RepresentsLeft ρ (Strong.track z) (leftDensity (Strong.track z))) :
    Paths.RepresentsLeft P (Strong.track (z ∘ Z)) (leftDensity (Strong.track (z ∘ Z))) :=
  (mZ.prodMap (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ)))).quasiMeasurePreserving).ae hl

end DotCM.Fields
#check @DotCM.Fields.left_law
#print axioms DotCM.Fields.left_law
#check @DotCM.Fields.left_pull
#print axioms DotCM.Fields.left_pull
