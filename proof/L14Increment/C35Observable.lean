import L14Increment.C35Average
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 180000

namespace TimeRead

variable {i : Option Stable.Index} {γ : ℝ} {ν δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}
  {φ : ℕ → ℕ} {ξ : ℕ → Base i} {z : Full} {T : ℝ≥0}
  {R : Rows i hg ν δ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}

theorem charge_meas (hu : Paths.PredictableField F.predictable u)
    (α j : ℝ) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω => Resolve.charge u α j f r p.1 p.2) := by
  let A : Set ((ℝ≥0 × Ω) × ℝ) := {p | p.2 ∈ Ioc (0:ℝ) (p.1.1:ℝ)}
  have ma : MeasurableSet A :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp measurable_fst.fst))
  have hm := ((Resolve.Untilt.price_meas hu α j f r).comp
    (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.2.toNNReal,p.1.2)) by fun_prop)).indicator ma
  convert (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable using 1
  funext p
  unfold Resolve.charge
  rw [← integral_indicator measurableSet_Ioc]
  rfl

theorem joint_formula {x : Paths.Field Ω} (hx : Paths.PredictableField F.predictable x)
    (hu : Paths.PredictableField F.predictable u) (a j : ℝ) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun p : ℝ × Ω => Real.exp
      (-(L14Increment.read x f r p.1.toNNReal p.2 - L14Increment.read u f r p.1.toNNReal p.2) -
        Resolve.charge (excessField j u (Group12.Increment.gap x u))
          a j f r p.1.toNNReal p.2)) := by
  have hv : Paths.PredictableField F.predictable (Group12.Increment.gap x u) := by
    unfold Paths.PredictableField at *
    exact hx.sub hu
  have hc := charge_meas (field_pred hu hv j) a j f r
  apply asReal (fun t ω => Real.exp
    (-(L14Increment.read x f r t ω - L14Increment.read u f r t ω) -
      Resolve.charge (excessField j u (Group12.Increment.gap x u)) a j f r t ω))
  exact Real.measurable_exp.comp (((joint_heat hx f r).sub (joint_heat hu f r)).neg.sub hc)

theorem pred_ambient {Z : Ω → Space} (hz : Measurable Z) :
    Paths.PredictableField (Filtration.const ℝ≥0 m le_rfl).predictable (display Z) :=
  display_pred (hZ:=hz) (fun t => (pastFilter hz).le t)

theorem joint_result (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun p : ℝ × Full => result i γ f r p.2 p.1) := by
  have hx := pred_ambient (Z:=fun z : Full => z.1.1.1) measurable_fst.fst.fst
  have hu := pred_ambient (Z:=fun z : Full => z.1.2.1) measurable_fst.snd.fst
  exact joint_formula hx hu (orderedAlpha i) (orderedAlpha i*γ) f r

theorem averaged_meas (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r a b : ℝ) :
    Measurable (averaged i γ f r a b) :=
  (((joint_result i γ f r).comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioo a b))).measurable

/-- A bounded representative on the whole record space, even off the ordered support. -/
def bounded (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r a b : ℝ) (z : Full) :=
  ∫ t in Ioo a b, clip (result i γ f r z t)

theorem bounded_meas (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r a b : ℝ) :
    Measurable (bounded i γ f r a b) :=
  ((clip_cont.measurable.comp ((joint_result i γ f r).comp measurable_swap)).stronglyMeasurable
    |>.integral_prod_right' (ν:=volume.restrict (Ioo a b))).measurable

theorem bounded_norm (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r a b : ℝ)
    (z : Full) : ‖bounded i γ f r a b z‖ ≤ (volume (Ioo a b)).toReal := by
  unfold bounded
  simpa only [one_mul, mul_one, Measure.real, Measure.restrict_apply_univ] using
    norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioo a b))
      (f:=fun t : ℝ => clip (result i γ f r z t)) (ae_of_all _ (fun _ => clip_norm _))

theorem result_range (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (f : Resolve.Probe) (r : ℝ) (T : ℝ≥0) :
    ∀ᵐ t ∂times T, result i γ f r z t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨s,_,ht,hs⟩ := ae_subseq hφ good lim T id strictMono_id f r
  filter_upwards [hs,ae_all_iff.mpr (fun n => (good (s n)).test_range (ht n) f r)]
    with t h1 h2
  exact isClosed_Icc.mem_of_tendsto h1 (.of_forall h2)

theorem bounded_limit (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (f : Resolve.Probe) (r : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Tendsto (fun n => finite R (φ n) f r a b (ξ n)) atTop
      (𝓝 (bounded i γ f r a b z)) := by
  have he : bounded i γ f r a b z = averaged i γ f r a b z := by
    apply integral_congr_ae
    filter_upwards [ae_mono (inside ha b) (result_range hφ good lim f r _)] with t ht
    exact clip_id ht
  rw [he]
  exact finite_limit hφ good lim f r ha b

end TimeRead
end SHEUnified.L14Increment
