import TriHeatEvents

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

/-- Replace an arbitrary base event by a bounded weight whenever every
prelimit past has the same conditional integrals. This equality transfers
to all measurable past events in the joint limit. -/
theorem transfer_weight {U : Type*} [TopologicalSpace U] [MetrizableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    (r : Relative P Y Q) (hY : ∀ i, Measurable (Y i))
    {f : Space → U} (hf : Continuous f)
    {C : Set Ω} (hc : MeasurableSet C) {g : Ω → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1)
    (eq : ∀ i (b : U →ᵇ ℝ), (∫ x in C, b (f (Y i x)) ∂P) =
      ∫ x, g x * b (f (Y i x)) ∂P)
    {D : Set U} (hd : MeasurableSet D) :
    (∫ x in Prod.fst ⁻¹' C, D.indicator (fun _ => (1:ℝ)) (f x.2) ∂Q) =
    ∫ x, g x.1 * D.indicator (fun _ => (1:ℝ)) (f x.2) ∂Q := by
  let Z := f ∘ (Prod.snd : Ω × Space → Space)
  have hz : Measurable Z := hf.measurable.comp measurable_snd
  let w := fun z : Ω × Space => ENNReal.ofReal (g z.1)
  have hw : Measurable w := (hg.comp measurable_fst).ennreal_ofReal
  have hw' (z : Ω × Space) : w z < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (Q.withDensity w) := isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (show (∫⁻ _z, (1:ℝ≥0∞) ∂Q) ≠ ∞ by simp)
      (lintegral_mono (fun x => by exact ENNReal.ofReal_le_one.mpr (hb x.1).2)))
  let L : FiniteMeasure U := ⟨(Q.restrict (Prod.fst ⁻¹' C)).map Z,inferInstance⟩
  let R : FiniteMeasure U := ⟨(Q.withDensity w).map Z,inferInstance⟩
  have eL {b : U → ℝ} (mb : Measurable b) : (∫ z, b z ∂L) =
      ∫ x in Prod.fst ⁻¹' C, b (f x.2) ∂Q := integral_map hz.aemeasurable mb.aestronglyMeasurable
  have eR {b : U → ℝ} (mb : Measurable b) : (∫ z, b z ∂R) =
      ∫ x, g x.1 * b (f x.2) ∂Q := by
    rw [show (∫ z, b z ∂R) = (∫ x, b (Z x) ∂Q.withDensity w) from
      integral_map hz.aemeasurable mb.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ hw')]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change (w z).toReal • b (Z z) = _
    rw [show (w z).toReal = g z.1 from ENNReal.toReal_ofReal (hb z.1).1]
    rfl
  have he : L = R := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro b
    rw [eL b.continuous.measurable,eR b.continuous.measurable]
    let B := b.compContinuous (⟨f,hf⟩ : C(Space,U))
    exact tendsto_nhds_unique ((r C hc B).congr' (Eventually.of_forall (fun i => eq i b)))
      (relative_weight r hY hg hb B)
  have hm : Measurable (D.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hd
  rw [← eL hm,← eR hm,he]

end SHEUnified.TriHeat
end
