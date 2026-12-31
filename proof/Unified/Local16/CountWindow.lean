import Unified.Local16.Window
import Unified.Local16.ShortChange

/-! Increments of the original count and the random compensator tested
on a deterministic stochastic rectangle. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal Classical
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {s t T : ℝ≥0} {B : Set Ω}
  (w : Test a F) (D : MarkedPRM a P F) {g : Ω × Point → ℝ}

theorem charge_adapted (hg : MarkedPredictable F g) : Adapted F (w.charge g) := by
  let k := w.weight g
  have hp : MarkedPredictable F k :=
    Measurable.mul (Measurable.exp (Measurable.neg hg)) w.pred
  intro t
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point => k (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    unfold MarkedPredictable at hp
    have hcomp := Measurable.comp hp (hu.prodMk measurable_snd.snd)
    exact hcomp
  convert (hm.stronglyMeasurable.integral_prod_right'
    (ν := (intensity a).restrict (before t))).measurable using 1
  ext ω
  apply setIntegral_congr_fun (before_meas t)
  intro p hp'
  simp [k,min_eq_left (show p.1 ≤ t from hp')]

def select (hb : MeasurableSet[F s] B) (t : ℝ≥0) : Test a F :=
  w.guard (f := fun z => window s t B (z.2.1,z.1)) ((window_pred hb t).comp measurable_fst)

omit m in
theorem select_integral {N : Measure Point} {f : Point → ℝ} (hf : Integrable f N)
    (hst : s ≤ t) (ht : t ≤ T) (B : Set Ω) (ω : Ω) :
    (∫ p in before T, if 0 < window s t B (p.1,ω) then f p else 0 ∂N) =
      (if ω ∈ B then (∫ p in before t, f p ∂N) - (∫ p in before s, f p ∂N) else 0) := by
  by_cases hw : ω ∈ B
  · let S := before t \ before s
    have hS : MeasurableSet S := (before_meas t).diff (before_meas s)
    have h : (fun p : Point => if 0 < window s t B (p.1,ω) then f p else 0) = S.indicator f := by
      funext p
      simp [window,S,indicator,hw,before,and_comm]
      split <;> simp
    have hsub : S ⊆ before T := fun _ hp => le_trans hp.1 ht
    rw [h,integral_indicator hS,Measure.restrict_restrict hS,inter_eq_self_of_subset_left hsub,
      ite_eq_left hw]
    exact setIntegral_sdiff (before_meas s) hf.integrableOn (fun _ hp => le_trans hp hst)
  · simp [window,indicator,hw]

theorem select_count (hb : MeasurableSet[F s] B) (hst : s ≤ t) (ht : t ≤ T) :
    (w.select hb t).count D T =ᵐ[P] B.indicator (w.count D t - w.count D s) := by
  filter_upwards [D.version w.A] with ω h
  have hi : Integrable (fun p => w.k (ω,p)) (D.N ω) :=
    MarkedPRM.finite_section w.A w.pred w.bound w.supp ω (h.trans_ne (ENNReal.natCast_ne_top _))
  exact select_integral hi hst ht B ω

theorem select_charge (hg : MarkedPredictable F g) (hg' : ∀ z, |g z| ≤ 1)
    (hb : MeasurableSet[F s] B) (hst : s ≤ t) (ht : t ≤ T) :
    (w.select hb t).charge g T = B.indicator (w.charge g t - w.charge g s) := by
  funext ω
  have h (p : Point) : (w.select hb t).weight g (ω,p) =
      if 0 < window s t B (p.1,ω) then w.weight g (ω,p) else 0 := by
    simp [select,guard,weight,mul_ite]
  unfold charge
  simp_rw [h]
  exact select_integral (section_int (w.weight_simple hg hg') ω) hst ht B ω

end Unified.Local16.Test
