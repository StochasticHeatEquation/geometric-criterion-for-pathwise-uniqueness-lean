import Unified.Local18.RealUpper

/-!
Transfer comparison from a coupled realization to the ordered joint
measure used by the upper bound. Only the terminal pair is mapped.
-/
noncomputable section
open MeasureTheory Set ProbabilityTheory Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def orderedProfiles : Set (FM × FM) :=
  {z | ∀ x : ℝ, recoveredProfile z.2 x ≤ recoveredProfile z.1 x}

theorem measurable_orderedProfiles : MeasurableSet orderedProfiles := by
  let S : Set (C(ℝ,ℝ≥0) × C(ℝ,ℝ≥0)) := {z | ∀ x, z.2 x ≤ z.1 x}
  have hs : IsClosed S := by
    rw [show S = ⋂ x : ℝ, {z : C(ℝ,ℝ≥0) × C(ℝ,ℝ≥0) | z.2 x ≤ z.1 x} by
      ext z; simp [S]]
    exact isClosed_iInter fun x => isClosed_le
      ((continuous_eval_const x).comp continuous_snd) ((continuous_eval_const x).comp continuous_fst)
  exact hs.measurableSet.preimage ((measurable_recover.comp measurable_fst).prodMk
    (measurable_recover.comp measurable_snd))

theorem regular_order_iff {μ ν : FM} (hm : μ ∈ regularMeasures) (hn : ν ∈ regularMeasures) :
    (ν : Measure ℝ) ≤ (μ : Measure ℝ) ↔ (μ, ν) ∈ orderedProfiles := by
  rw [recover_spec hn, recover_spec hm]
  refine ⟨continuous_density_order (recoveredProfile ν).continuous (recoveredProfile μ).continuous,
    fun h => ?_⟩
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.coe_le_coe.mpr (h x))

theorem terminal_join {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → FM} (mx : Measurable X) (my : Measurable Y)
    (rx : ∀ᵐ η ∂P.map X, η ∈ regularMeasures) (ry : ∀ᵐ η ∂P.map Y, η ∈ regularMeasures)
    (ord : ∀ᵐ ω ∂P, (Y ω : Measure ℝ) ≤ (X ω : Measure ℝ)) :
    ∃ J : Measure (FM × FM), IsProbabilityMeasure J ∧
      J.map Prod.fst = P.map X ∧ J.map Prod.snd = P.map Y ∧
      ∀ᵐ z ∂J, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ) := by
  let f := fun ω => (X ω,Y ω)
  have mf : Measurable f := mx.prodMk my
  have hx : (P.map f).map Prod.fst = P.map X := Measure.map_map measurable_fst mf
  have hy : (P.map f).map Prod.snd = P.map Y := Measure.map_map measurable_snd mf
  refine ⟨P.map f, (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance,
    hx, hy, ?_⟩
  have ho : ∀ᵐ z ∂P.map f, z ∈ orderedProfiles := by
    apply (ae_map_iff mf.aemeasurable measurable_orderedProfiles).mpr
    filter_upwards [ae_of_ae_map mx.aemeasurable rx, ae_of_ae_map my.aemeasurable ry, ord]
      with ω r s h using (regular_order_iff r s).mp h
  rw [← hx] at rx
  rw [← hy] at ry
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable rx,
    ae_of_ae_map measurable_snd.aemeasurable ry, ho] with z r s h using (regular_order_iff r s).mpr h

def orderedSamples.{v} (Q : Kernel FM FM) : Prop :=
  ∀ μ ν : FM, μ ≠ 0 → ν ≠ 0 →
    ∃ (Ω : Type v) (_m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → FM), Measurable X ∧ Measurable Y ∧
      P.map X = Q (μ + ν) ∧ P.map Y = Q μ ∧
      ∀ᵐ ω ∂P, (Y ω : Measure ℝ) ≤ (X ω : Measure ℝ)

theorem positiveOrder_of_samples.{v} {Q : Kernel FM FM}
    (reg : ∀ μ, μ ≠ 0 → ∀ᵐ η ∂Q μ, η ∈ regularMeasures)
    (h : orderedSamples.{v} Q) : positiveOrder Q := by
  intro μ ν hm hn
  obtain ⟨Ω,m,P,prob,X,Y,mx,my,hx,hy,ord⟩ := h μ ν hm hn
  have hp : μ + ν ≠ 0 := by
    intro he
    have e : (μ : Measure ℝ) + (ν : Measure ℝ) = 0 := congrArg FiniteMeasure.toMeasure he
    have eu := congrArg (fun ρ : Measure ℝ => ρ univ) e
    change (μ : Measure ℝ) univ + (ν : Measure ℝ) univ = 0 at eu
    exact hm (Subtype.ext (Measure.measure_univ_eq_zero.mp (add_eq_zero.mp eu).1))
  have rx := reg (μ+ν) hp
  have ry := reg μ hm
  rw [← hx] at rx ⊢
  rw [← hy] at ry ⊢
  exact terminal_join mx my rx ry ord

end Unified.Local18
