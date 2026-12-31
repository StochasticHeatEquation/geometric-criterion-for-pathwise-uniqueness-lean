import R4Cut
import R4Square
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader DotCMCompact.SignedMild
variable {E : Type*} [MeasurableSpace E] {s h : ℝ≥0}

def Sq (s h : ℝ≥0) (k x : ℝ) (z : Strong.Cad) : Prop :=
  MemLp (ClockRoot.realField (Zoom.field h k x (leftDensity (Strong.track (fun _ : Unit => z)))) ())
    2 (slab (s/h) (s/h+1))

theorem square_law {Z : Ω → E} {z : E → Strong.Cad} (mZ : Measurable Z) (mz : Measurable z)
    {k x : ℝ} (hs : ∀ᵐ ω ∂P, MemLp (ClockRoot.realField
      (Zoom.field h k x (leftDensity (Strong.track (z ∘ Z)))) ω) 2 (slab (s/h) (s/h+1))) :
    ∀ᵐ e ∂P.map Z, Sq s h k x (z e) :=
  (ae_map_iff mZ.aemeasurable (square_raw mz h k x (slab (s/h) (s/h+1)))).mpr hs

theorem shift_left (s : ℝ≥0) (z : Strong.Cad) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim z.val (s+t) = Function.leftLim (Strong.tail s z).val t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have h : Tendsto (s + ·) (𝓝[<] t) (𝓝[<] (s+t)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((show Continuous (fun y : ℝ≥0 => s+y) from continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using add_lt_add_right (show y < t from hy) s
  exact tendsto_nhds_unique ((z.property.tendsto_nhdsLT_leftLim _).comp h)
    ((Strong.tail s z).property.tendsto_nhdsLT_leftLim t)

theorem cut_left (s : ℝ≥0) {z : Ω → Strong.Cad}
    (hl : Paths.RepresentsLeft P (Strong.track z) (leftDensity (Strong.track z))) :
    Paths.RepresentsLeft P (cut s z) (leftDensity (cut s z)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) (s:ℝ)).quasiMeasurePreserving.restrict
    (show MapsTo ((s:ℝ) + ·) (Ioi (0:ℝ)) (Ioi 0) from fun _ ht =>
      add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) ht)
  filter_upwards [((MeasurePreserving.id P).quasiMeasurePreserving.prodMap h).ae hl,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p hp ht
  change FiniteMeasure.toMeasure (Function.leftLim (z p.1).val ((s:ℝ)+p.2).toNNReal) =
    Paths.densityMeasure (fromPath ((s:ℝ)+p.2).toNNReal (z p.1).val) at hp
  have ht' := Real.toNNReal_pos.mpr (show 0 < p.2 from ht)
  rw [Real.toNNReal_add (NNReal.coe_nonneg _) (show 0 < p.2 from ht).le,Real.toNNReal_coe,
    shift_left s (z p.1) ht',Gate.left_at_cut (z p.1) s ht'] at hp
  exact hp

end DotCM.Fields
#check @DotCM.Fields.square_law
#print axioms DotCM.Fields.square_law
#check @DotCM.Fields.shift_left
#print axioms DotCM.Fields.shift_left
#check @DotCM.Fields.cut_left
#print axioms DotCM.Fields.cut_left
