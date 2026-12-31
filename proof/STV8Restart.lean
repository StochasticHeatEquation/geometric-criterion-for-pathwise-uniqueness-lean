import STV8Entry
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Accept the restricted product identities for every starting event,
as used in L15, without postulating an extra conditional kernel identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

local instance inhabitedCad : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : Ω → Pair} {A : Set Ω}
    {X Y : Ω → State} {E : Type} [MeasurableSpace E] {L : Measure E}
    [IsProbabilityMeasure L] {f : Reader E}

def readBoth (f : Reader E) (p : (State × State) × E) : Pair :=
  readPair f p.1.1 p.1.2 p.2

theorem readBoth_meas (hf : Measurable f) : Measurable (readBoth f) :=
  (hf.comp ((measurable_fst.fst).prodMk measurable_snd)).prodMk
    (hf.comp ((measurable_fst.snd).prodMk measurable_snd))

def JointOnStart (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Z : Ω → Pair) (A : Set Ω) (L : Measure E) (f : Reader E) (X Y : Ω → State) :=
  ∀ B, MeasurableSet[F 0] B → B ⊆ A →
    (P.restrict B).map Z =
      (((P.restrict B).map (fun w => (X w,Y w))).prod L).map (readBoth f)

omit [IsProbabilityMeasure P] in
theorem readBoth_integral (hf : Measurable f) (hx : Measurable X) (hy : Measurable Y)
    {T : Set Pair} (ht : MeasurableSet T) :
    (P.map (fun w => (X w,Y w))).prod L (readBoth f ⁻¹' T) =
      ∫⁻ w, (L.map (readPair f (X w) (Y w))) T ∂P := by
  rw [Measure.prod_apply (readBoth_meas hf ht),
    lintegral_map (measurable_measure_prodMk_left (readBoth_meas hf ht)) (hx.prodMk hy)]
  simp_rw [Measure.map_apply (pair_meas hf _ _) ht]
  rfl

theorem pairLaw_of_joint (mz : Measurable Z) (ha : MeasurableSet[F 0] A)
    (hf : Measurable f) (mx : Measurable[F 0] X) (my : Measurable[F 0] Y)
    (h : JointOnStart P F Z A L f X Y) : PairLaw P F Z A L f X Y := by
  let _ : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down (F 0)
  let U := (ULift.up : Ω → ULift.{0} Ω)
  have he : MeasurableSpace.comap U inferInstance = F 0 := by
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down (F 0)) = _
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have mu : Measurable U := Measurable.of_comap_le (he.trans_le (F.le 0))
  have mu0 : Measurable[F 0] U := Measurable.of_comap_le he.le
  have md : @Measurable (ULift.{0} Ω) Ω _ (F 0) ULift.down := Measurable.of_comap_le le_rfl
  let K : Kernel (ULift.{0} Ω) Pair := ⟨fun w => L.map (readPair f (X w.down) (Y w.down)),by
    refine Measure.measurable_of_measurable_coe _ fun T ht => ?_
    simp_rw [Measure.map_apply (pair_meas hf _ _) ht]
    exact (measurable_measure_prodMk_left (ν:=L) (readBoth_meas hf ht)).comp
      ((mx.comp md).prodMk (my.comp md))⟩
  have _ : IsMarkovKernel K := ⟨fun w => ⟨by
    change L.map (readPair f (X w.down) (Y w.down)) univ = 1
    rw [Measure.map_apply (pair_meas hf _ _) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  have hsame : condDistrib Z U P =ᵐ[(P.restrict A).map U] K := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro S T hS hT
    rw [Measure.compProd_apply_prod hS hT,Measure.compProd_apply_prod hS hT,
      Measure.restrict_map mu hS,lintegral_map (Kernel.measurable_coe _ hT) mu,
      lintegral_map (Kernel.measurable_coe _ hT) mu,Measure.restrict_restrict (mu hS)]
    have hb := (mu0 hS).inter ha
    rw [setLIntegral_condDistrib_of_measurableSet mu mz.aemeasurable hT (by rw [he]; exact hb)]
    have hj := congrArg (fun p : Measure Pair => p T) (h _ hb inter_subset_right)
    rw [Measure.map_apply mz hT,Measure.restrict_apply (mz hT),inter_comm,
      Measure.map_apply (readBoth_meas hf) hT,
      readBoth_integral hf (mx.mono (F.le 0) le_rfl) (my.mono (F.le 0) le_rfl) hT] at hj
    exact hj
  exact (ae_restrict_iff' (F.le 0 _ ha)).mp (ae_of_ae_map mu.aemeasurable hsame)

end DS5.Success.V8

#check @DS5.Success.V8.pairLaw_of_joint
#print axioms DS5.Success.V8.pairLaw_of_joint
