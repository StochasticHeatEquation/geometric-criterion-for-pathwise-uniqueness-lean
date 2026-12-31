import L14Increment.StableActual
import Actual.WeakLaw
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage
variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {B : Type} [MeasurableSpace B] [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B]
  [BorelSpace B] [BorelSpace (B × ℝ)]
  {X : ℕ → Ξ → B} {Z : Ω → B} {Y : ℕ → Ξ → ℝ} {W : Ω → ℝ}

/-- Extended mapping on support. Neither the moving good samples nor
    the pointwise graph extension must be Borel. -/
theorem moving (lim : TendstoInDistribution X atTop Z (fun _ => Q) P)
    (hy : ∀ n, Measurable (Y n)) (hw : Measurable W)
    (G : ℕ → Set Ξ) (good : ∀ n, ∀ᵐ x ∂Q, x ∈ G n)
    (along : ∀ᵐ ω ∂P, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ x : ℕ → Ξ, (∀ n, x n ∈ G (φ n)) →
      Tendsto (fun n => X (φ n) (x n)) atTop (𝓝 (Z ω)) →
      Tendsto (fun n => Y (φ n) (x n)) atTop (𝓝 (W ω))) :
    TendstoInDistribution (fun n x => (X n x,Y n x)) atTop (fun ω => (Z ω,W ω))
      (fun _ => Q) P := by
  letI : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  have hu (n) := (lim.forall_aemeasurable n).prodMk (hy n).aemeasurable
  have hv := lim.aemeasurable_limit.prodMk hw.aemeasurable
  refine ⟨hu,hv,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro K hk
  simp only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (hu _) hk.measurableSet,
    Measure.map_apply_of_aemeasurable hv hk.measurableSet]
  let S := fun n => {b : B | ∃ x ∈ G n, X n x = b ∧ (X n x,Y n x) ∈ K}
  let T := {b : B | ∃ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 b, z.2 ∈ S z.1}
  have m := Limit.moving_limsup lim S T (fun b h => by
    by_contra k
    exact h k)
  refine (limsup_le_limsup ?_).trans (m.trans (measure_mono_ae ?_))
  · filter_upwards with n
    apply measure_mono_ae
    filter_upwards [good n] with x hx
    intro he
    exact ⟨x,hx,rfl,he⟩
  · filter_upwards [along] with ω h
    intro he
    have ht : ∃ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 (Z ω), z.2 ∈ S z.1 := he
    obtain ⟨z,hz,hall⟩ := frequently_iff_seq_forall.mp ht
    have hu : Tendsto (fun n => (z n).1) atTop atTop := tendsto_fst.comp hz
    obtain ⟨ψ,hψ,hφ⟩ := strictMono_subseq_of_tendsto_atTop hu
    let φ := fun n => (z (ψ n)).1
    have he' (n) : ∃ x ∈ G (φ n), X (φ n) x = (z (ψ n)).2 ∧ (X (φ n) x,Y (φ n) x) ∈ K :=
      hall (ψ n)
    choose x gx ex kx using he'
    have tx : Tendsto (fun n => X (φ n) (x n)) atTop (𝓝 (Z ω)) :=
      ((tendsto_snd.comp hz).comp hψ.tendsto_atTop).congr' (Eventually.of_forall fun n => (ex n).symm)
    exact hk.mem_of_tendsto (tx.prodMk_nhds (h φ hφ x gx tx)) (Eventually.of_forall kx)

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.moving
