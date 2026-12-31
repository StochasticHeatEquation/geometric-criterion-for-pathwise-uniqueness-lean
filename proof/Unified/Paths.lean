import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Cadlag

/-! Measure paths and versions for Definition 1.1. The density convention follows
DensityBranching.Statement (13e52efb), but the predictable density represents
left limits only in product measure. No law, equation or noise is postulated. -/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Unified.Paths

abbrev Field (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ≥0
abbrev Process (Ω : Type*) := ℝ≥0 → Ω → FiniteMeasure ℝ

def densityMeasure (v : ℝ → ℝ≥0) : Measure ℝ :=
  volume.withDensity fun x => (v x : ℝ≥0∞)

/-- A fixed-time continuous representative is unique everywhere in space. -/
theorem density_unique {v w : ℝ → ℝ≥0} (hv : Continuous v) (hw : Continuous w)
    (h : densityMeasure v = densityMeasure w) : v = w := by
  have he : (fun x => (v x : ℝ≥0∞)) =ᵐ[volume] (fun x => (w x : ℝ≥0∞)) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp h
  apply (hv.ae_eq_iff_eq volume hw).mp
  filter_upwards [he] with x hx using ENNReal.coe_injective hx

variable {Ω : Type*}

def PredictableField (pred : MeasurableSpace (ℝ≥0 × Ω)) (u : Field Ω) : Prop :=
  Measurable[pred.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2)

variable [m : MeasurableSpace Ω]

/-- Product measure with the sample coordinate first and positive Lebesgue time second. -/
def RepresentsLeft (P : Measure Ω) (X : Process Ω) (u : Field Ω) : Prop :=
  ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      densityMeasure (u p.2.toNNReal p.1)

/-- Path and density clauses only. No restriction on the deterministic measure at zero.
The spatially continuous representative is chosen separately for each positive time. -/
structure PathData (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ)
    (μ : FiniteMeasure ℝ) (X : Process Ω) (u : Field Ω) : Prop where
  adapted : Adapted F X
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  gaussian : α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  predictable : PredictableField F.predictable u
  leftDensity : RepresentsLeft P X u
  fixed : ∀ t : ℝ≥0, 0 < t → ∃ v : Ω → ℝ → ℝ≥0,
    (∀ x, Measurable fun ω => v ω x) ∧
    ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X t ω : Measure ℝ) = densityMeasure (v ω)

/-- A strict test-function gap would persist on a right interval.
Passing to the left limit inside that interval contradicts equality a.e. -/
theorem test_le_of_left_ae {X Y : ℝ≥0 → FiniteMeasure ℝ}
    (hx : IsCadlag X) (hy : IsCadlag Y)
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), X.leftLim s.toNNReal = Y.leftLim s.toNNReal)
    {φ : FiniteMeasure ℝ → ℝ} (hc : Continuous φ) (t : ℝ≥0) : φ (X t) ≤ φ (Y t) := by
  by_contra! hlt
  obtain ⟨a, hya, hax⟩ := exists_between hlt
  obtain ⟨b, hab, hbx⟩ := exists_between hax
  have hg : ∀ᶠ r in 𝓝[>] t, b < φ (X r) ∧ φ (Y r) < a :=
    (((hc.tendsto _).comp (hx.isRightContinuous t)).eventually (lt_mem_nhds hbx)).and
      (((hc.tendsto _).comp (hy.isRightContinuous t)).eventually (gt_mem_nhds hya))
  obtain ⟨d, htd, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  have htd' : (t : ℝ) < d := htd
  obtain ⟨s, hs, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr htd')).ne'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hr => lt_of_le_of_lt t.2 hr.1) h)
  have hs' : s.toNNReal ∈ Ioo t d := by
    change (t : ℝ) < (s.toNNReal : ℝ) ∧ (s.toNNReal : ℝ) < (d : ℝ)
    rwa [Real.coe_toNNReal s (t.2.trans hs.1.le)]
  have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hs'.1⟩
  have hp : ∀ᶠ r in 𝓝[<] s.toNNReal, b < φ (X r) ∧ φ (Y r) < a :=
    mem_of_superset (Ioo_mem_nhdsLT_of_mem ⟨hs'.1, hs'.2.le⟩) hd
  have h₁ : b ≤ φ (X.leftLim s.toNNReal) :=
    ge_of_tendsto ((hc.tendsto _).comp (hx.tendsto_nhdsLT_leftLim _)) (hp.mono fun _ hr => hr.1.le)
  have h₂ : φ (Y.leftLim s.toNNReal) ≤ a :=
    le_of_tendsto ((hc.tendsto _).comp (hy.tendsto_nhdsLT_leftLim _)) (hp.mono fun _ hr => hr.2.le)
  rw [he] at h₁
  exact hab.not_ge (h₁.trans h₂)

variable {P : Measure Ω} {X Y : Process Ω} {u : Field Ω}

/-- One probability-one event controls all times, including zero and jump times. -/
theorem indistinguishable_of_left (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : RepresentsLeft P X u) (hv : RepresentsLeft P Y u) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hx, hy, Measure.ae_ae_of_ae_prod hu, Measure.ae_ae_of_ae_prod hv] with ω hX hY huω hvω
  have he : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Function.leftLim (fun t => X t ω) s.toNNReal =
      Function.leftLim (fun t => Y t ω) s.toNNReal := by
    filter_upwards [huω, hvω] with s hs ht using
      FiniteMeasure.toMeasure_injective (hs.trans ht.symm)
  intro t
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hc : Continuous (fun μ : FiniteMeasure ℝ => ∫ x, f x ∂μ) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  exact le_antisymm (test_le_of_left_ae hX hY he hc t)
    (test_le_of_left_ae hY hX (he.mono fun _ e => e.symm) hc t)

/-- Joint pushforward with any shared observable on the same sample space.
The path coordinate uses the product σ-field. This compares reconstructions,
without deriving equality of the underlying densities from equality of drivers. -/
theorem joint_map_of_left {S : Type*} [MeasurableSpace S] (Z : Ω → S)
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : RepresentsLeft P X u) (hv : RepresentsLeft P Y u) :
    P.map (fun ω => (Z ω, fun t => X t ω)) = P.map (fun ω => (Z ω, fun t => Y t ω)) := by
  apply Measure.map_congr
  filter_upwards [indistinguishable_of_left hx hy hu hv] with ω hω
  exact congrArg (Prod.mk (Z ω)) (funext hω)

end Unified.Paths
