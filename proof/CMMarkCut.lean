import CMFrozenWhite
import CMStableReaderHeat

/-! The measurable path density reader agrees with its deterministic
restart pointwise in space at every strictly positive elapsed time. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open SHEUnified.Group22.PathReader (fromPath fromPath_measurable leftDensity reader
  samples_limit cellRead_limit)
open DotCM.Mix (Data0 frozenField atCutField CutBounds boxPower)
open DS5.Freeze (Averaged)
open DS5.Physical (HeatBox)
open Unified.Local17
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {γ q l L H : ℝ} {b : Strong.Fixed a.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ}

theorem left_at_cut (z : Strong.Cad) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    fromPath (s+t) z.val = fromPath t (Strong.tail s z).val := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have h : Tendsto (s + ·) (𝓝[<] t) (𝓝[<] (s+t)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((show Continuous (fun y : ℝ≥0 => s+y) from continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using add_lt_add_right (show y < t from hy) s
  have e : Function.leftLim z.val (s+t) = Function.leftLim (Strong.tail s z).val t :=
    tendsto_nhds_unique ((z.property.tendsto_nhdsLT_leftLim _).comp h)
      ((Strong.tail s z).property.tendsto_nhdsLT_leftLim t)
  funext y
  unfold fromPath reader
  simp_rw [cellRead_limit (samples_limit (show 0 < s+t by positivity) z.property),
    cellRead_limit (samples_limit ht (Strong.tail s z).property),e]

abbrev fresh (D : MarkedPRM a P F) (s : ℝ≥0) [F.IsComplete P] [F.IsRightContinuous] :=
  Shift.randomPRM D (τ:=fun _ => s) (Strong.at_stop F s)

variable [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM a P F)

omit [IsProbabilityMeasure ρ] in
theorem fresh_read (ha : RootAux.Admissible a.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=a) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) :
    let Z := fullArray (fresh D s) .all
    Indep (F s) (MeasurableSpace.comap Z inferInstance) P ∧
    ∀ᵐ ω ∂P, Strong.tail s (r (μ,fullArray D .all ω)) =
      r (atState r μ s (fullArray D .all ω),Z ω) := by
  intro Z
  have y := Strong.realize_marked D μ (b:=b) ha hr
  have mZ : Measurable Z := fullArray_meas_filtered (fresh D s) .all
  have hZ := ShortV8.shift_law mZ (Strong.marked_after_events (b:=b) y hr s)
  constructor
  · rw [Indep_iff]
    rintro A _ hA ⟨B,hB,rfl⟩
    have u := hZ univ MeasurableSet.univ B hB
    rw [univ_inter,measure_univ,one_mul] at u
    rw [u]
    exact hZ A hA B hB
  · filter_upwards [Strong.marked_restart_all (b:=b) y hr s,Strong.marked_record_shift D s] with ω h e
    apply Subtype.ext
    funext t
    rw [show Z ω = _ from e]
    exact h t

end DotCM.Gate
#check @DotCM.Gate.left_at_cut
#print axioms DotCM.Gate.left_at_cut
#check @DotCM.Gate.fresh_read
#print axioms DotCM.Gate.fresh_read
