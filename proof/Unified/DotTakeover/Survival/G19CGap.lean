import Unified.Paths
import Unified.DotTakeover.Survival.G19BAnalytic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Positivity.Basic

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19
open Unified
local notation "FM" => FiniteMeasure ℝ

variable {ι : Type*} {L : Filter ι} {X U Z : ι → FM} {x u z : FM}

theorem gap_order_limit [L.NeBot] (hx : Tendsto X L (𝓝 x)) (hu : Tendsto U L (𝓝 u))
    (split : ∀ s, X s = U s + Z s) : u.toMeasure ≤ x.toMeasure := by
  have h (f : ℝ →ᵇ ℝ≥0) :
      (∫⁻ y, (f y : ℝ≥0∞) ∂u.toMeasure) ≤ ∫⁻ y, (f y : ℝ≥0∞) ∂x.toMeasure := by
    refine le_of_tendsto_of_tendsto'
      (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hu f)
      (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx f) ?_
    intro i
    rw [split,FiniteMeasure.toMeasure_add]
    exact lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
  refine Measure.le_iff.mpr fun A mA => ?_
  rw [mA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top u.toMeasure A)]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun hk => ?_
  exact (le_of_tendsto_of_tendsto'
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hk u.toMeasure)
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hk x.toMeasure)
    (fun n => h (hk.apprSeq n))).trans (measure_mono sub)

theorem gap_integral (u z : FM) (f : ℝ →ᵇ ℝ) :
    (∫ y, f y ∂(u+z).toMeasure) = (∫ y, f y ∂u.toMeasure) + ∫ y, f y ∂z.toMeasure :=
  integral_add_measure (f.integrable _) (f.integrable _)

theorem gap_limit (hx : Tendsto X L (𝓝 x)) (hu : Tendsto U L (𝓝 u))
    (split : ∀ s, X s = U s + Z s) (e : x = u + z) : Tendsto Z L (𝓝 z) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have t := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hu f)
  simpa only [split,e,gap_integral,add_sub_cancel_left] using t

theorem gap_cancel {ν δ v : FM} (h : ν + δ = ν + v) : δ = v := by
  have e := congrArg FiniteMeasure.toMeasure h
  rw [FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add,
      add_comm ν.toMeasure,add_comm ν.toMeasure v.toMeasure] at e
  exact FiniteMeasure.toMeasure_injective
    (by simpa only [Measure.add_sub_cancel] using congrArg (· - ν.toMeasure) e)

variable {X U Z : ℝ≥0 → FM}

theorem gap_cadlag (hx : IsCadlag X) (hu : IsCadlag U)
    (split : ∀ s, X s = U s + Z s) : IsCadlag Z := by
  refine ⟨fun s => gap_limit (hx.isRightContinuous s) (hu.isRightContinuous s) split (split s),?_⟩
  intro s
  by_cases h : s = 0
  · subst s
    exact ⟨Z 0,by simp⟩
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,bot_lt_iff_ne_bot.mpr h⟩
  have a := hx.tendsto_nhdsLT_leftLim s
  have b := hu.tendsto_nhdsLT_leftLim s
  have le := gap_order_limit a b split
  let y : FM := ⟨(X.leftLim s).toMeasure - (U.leftLim s).toMeasure, inferInstance⟩
  refine ⟨y,gap_limit a b split ?_⟩
  rw [add_comm]
  exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le le).symm

theorem gap_left (hx : IsCadlag X) (hu : IsCadlag U) (split : ∀ s, X s = U s + Z s)
    {s : ℝ≥0} (hs : 0 < s) :
    X.leftLim s = U.leftLim s + Z.leftLim s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  have t := (hu.tendsto_nhdsLT_leftLim s).add ((gap_cadlag hx hu split).tendsto_nhdsLT_leftLim s)
  exact tendsto_nhds_unique (hx.tendsto_nhdsLT_leftLim s)
    (t.congr' (Eventually.of_forall fun i => (split i).symm))

theorem gap_continuous (hx : Continuous X) (hu : Continuous U)
    (split : ∀ s, X s = U s + Z s) : Continuous Z :=
  continuous_iff_continuousAt.mpr fun s => gap_limit (hx.tendsto s) (hu.tendsto s) split (split s)

theorem gap_density_split {X U Z : FM} {x u : ℝ → ℝ≥0}
    (mx : Measurable x) (mu : Measurable u) (e : X = U + Z)
    (ex : X.toMeasure = Paths.densityMeasure x) (eu : U.toMeasure = Paths.densityMeasure u) :
    Z.toMeasure = Paths.densityMeasure (fun y => x y - u y) ∧
      ∀ᵐ y ∂volume, x y = u y + (x y - u y) := by
  let A := {y | x y ≤ u y}
  have ma : MeasurableSet A := measurableSet_le mx mu
  obtain ⟨ix,hx⟩ := density_charge mx ex ma
  obtain ⟨iu,hu⟩ := density_charge mu eu ma
  have nn : 0 ≤ᵐ[volume.restrict A] fun y => (u y:ℝ) - (x y:ℝ) :=
    (ae_restrict_mem ma).mono fun y hy => sub_nonneg.mpr (NNReal.coe_le_coe.mpr hy)
  have le : U.toMeasure.real A ≤ X.toMeasure.real A := by
    rw [e,FiniteMeasure.toMeasure_add,measureReal_add_apply]
    exact le_add_of_nonneg_right measureReal_nonneg
  have zero : (∫ y in A, ((u y:ℝ) - (x y:ℝ))) = 0 :=
    le_antisymm (by rw [integral_sub iu ix,← hu,← hx]; exact sub_nonpos.mpr le)
      (integral_nonneg_of_ae nn)
  have he := (integral_eq_zero_iff_of_nonneg_ae nn (iu.sub ix)).mp zero
  have add : ∀ᵐ y ∂volume, x y = u y + (x y - u y) := by
    filter_upwards [(ae_restrict_iff' ma).mp he] with y hy
    have uy : u y ≤ x y := by
      rcases le_total (x y) (u y) with h|h
      · exact (NNReal.eq (sub_eq_zero.mp (hy h))).le
      exact h
    exact (add_tsub_cancel_of_le uy).symm
  refine ⟨?_,add⟩
  have t : X.toMeasure = U.toMeasure + Paths.densityMeasure (fun y => x y - u y) := by
    rw [eu,ex,Paths.densityMeasure,Paths.densityMeasure,Paths.densityMeasure,
      ← withDensity_add_left mu.coe_nnreal_ennreal]
    apply withDensity_congr_ae
    filter_upwards [add] with y hy
    exact (congrArg (fun r : ℝ≥0 => (r:ℝ≥0∞)) hy).trans (ENNReal.coe_add ..)
  rw [e,FiniteMeasure.toMeasure_add,add_comm U.toMeasure,add_comm U.toMeasure] at t
  simpa only [Measure.add_sub_cancel] using congrArg (· - U.toMeasure) t

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {x u z : Paths.Field Ω}
    {ν δ : FM} {α : ℝ}

def gapDensity (x u : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => x t w y - u t w y

theorem gap_predictable (mx : Paths.PredictableField F.predictable x)
    (mu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField F.predictable (gapDensity x u) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub mx mu

theorem gap_section (mx : Paths.PredictableField F.predictable x) (s : ℝ≥0) (ω : Ω) :
    Measurable (x s ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => x p.1.1 p.1.2 p.2) := mx
  exact a.comp ((measurable_const (a := (s,ω))).prodMk measurable_id)

theorem gap_left_data (hx : Paths.PathData P F α (ν+δ) X x)
    (hu : Paths.PathData P F α ν U u)
    (e : ∀ᵐ ω ∂P, ∀ s, X s ω = U s ω + Z s ω) :
    Paths.RepresentsLeft P Z (gapDensity x u) ∧
      ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), ∀ᵐ y ∂volume,
        x p.2.toNNReal p.1 y = u p.2.toNNReal p.1 y + gapDensity x u p.2.toNNReal p.1 y := by
  have core : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (Function.leftLim (fun s => Z s p.1) p.2.toNNReal).toMeasure =
          Paths.densityMeasure (gapDensity x u p.2.toNNReal p.1) ∧
      ∀ᵐ y ∂volume, x p.2.toNNReal p.1 y =
        u p.2.toNNReal p.1 y + gapDensity x u p.2.toNNReal p.1 y := by
    filter_upwards [hx.leftDensity, hu.leftDensity, Measure.quasiMeasurePreserving_fst.ae hx.cadlag,
      Measure.quasiMeasurePreserving_fst.ae hu.cadlag, Measure.quasiMeasurePreserving_fst.ae e,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p a b cx cu eq pos
    exact gap_density_split (gap_section hx.predictable _ _) (gap_section hu.predictable _ _)
      (gap_left cx cu eq (Real.toNNReal_pos.mpr pos)) a b
  exact ⟨core.mono fun _ h => h.1,core.mono fun _ h => h.2⟩

theorem gap_path_data (hx : Paths.PathData P F α (ν+δ) X x)
    (hu : Paths.PathData P F α ν U u) (ad : Adapted F Z)
    (e : ∀ᵐ ω ∂P, ∀ s, X s ω = U s ω + Z s ω) :
    Paths.PathData P F α δ Z (gapDensity x u) := by
  refine ⟨ad,?_,?_,?_,gap_predictable hx.predictable hu.predictable,(gap_left_data hx hu e).1,?_⟩
  · filter_upwards [hx.initial,hu.initial,e] with ω a b eq
    rw [eq 0,b] at a
    exact gap_cancel a
  · filter_upwards [hx.cadlag,hu.cadlag,e] with ω a b eq
    exact gap_cadlag a b eq
  · intro two
    filter_upwards [hx.gaussian two,hu.gaussian two,e] with ω a b eq
    exact gap_continuous a b eq
  intro t ht
  obtain ⟨f,mf,cf⟩ := hx.fixed t ht
  obtain ⟨g,mg,cg⟩ := hu.fixed t ht
  refine ⟨fun w y => f w y - g w y,fun y => (mf y).sub (mg y),?_⟩
  filter_upwards [cf,cg,e] with ω a b eq
  exact ⟨a.1.sub b.1,(gap_density_split a.1.measurable b.1.measurable (eq t) a.2 b.2).1⟩

theorem gap_zero_path (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ) :
    Paths.PathData P F α 0 0 0 := by
  refine ⟨fun _ => measurable_const,ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => continuous_const.isCadlag,
    fun _ => ae_of_all _ fun _ => continuous_const,?_,?_,?_⟩
  · unfold Paths.PredictableField
    exact measurable_const
  · apply ae_of_all
    intro p
    have h : Function.leftLim (fun _ : ℝ≥0 => (0 : FM)) p.2.toNNReal = 0 :=
      ContinuousWithinAt.leftLim_eq continuousWithinAt_const
    simp [Paths.densityMeasure,h]
  intro t _
  exact ⟨0,fun _ => measurable_const,ae_of_all _ fun _ => ⟨continuous_const,by simp [Paths.densityMeasure]⟩⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.gap_order_limit
#print axioms SHEUnified.Group19.gap_order_limit
#check @SHEUnified.Group19.gap_integral
#print axioms SHEUnified.Group19.gap_integral
#check @SHEUnified.Group19.gap_limit
#print axioms SHEUnified.Group19.gap_limit
#check @SHEUnified.Group19.gap_cancel
#print axioms SHEUnified.Group19.gap_cancel
#check @SHEUnified.Group19.gap_cadlag
#print axioms SHEUnified.Group19.gap_cadlag
#check @SHEUnified.Group19.gap_left
#print axioms SHEUnified.Group19.gap_left
#check @SHEUnified.Group19.gap_continuous
#print axioms SHEUnified.Group19.gap_continuous
#check @SHEUnified.Group19.gap_density_split
#print axioms SHEUnified.Group19.gap_density_split
#check @SHEUnified.Group19.gapDensity
#print axioms SHEUnified.Group19.gapDensity
#check @SHEUnified.Group19.gap_predictable
#print axioms SHEUnified.Group19.gap_predictable
#check @SHEUnified.Group19.gap_section
#print axioms SHEUnified.Group19.gap_section
#check @SHEUnified.Group19.gap_left_data
#print axioms SHEUnified.Group19.gap_left_data
#check @SHEUnified.Group19.gap_path_data
#print axioms SHEUnified.Group19.gap_path_data
#check @SHEUnified.Group19.gap_zero_path
#print axioms SHEUnified.Group19.gap_zero_path
