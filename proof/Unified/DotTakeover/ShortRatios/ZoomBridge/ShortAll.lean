import Unified.DotTakeover.ShortRatios.Group12.ShortRatios
import Unified.Local17.OrderedWeakKernel
import Unified.Theory02.WhiteTerminal
import Unified.Theory01.JumpTerminal

/-! The short estimates use one physical kernel for all deterministic finite starts.
The law identity is for the original weak equation, including a zero start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.ZoomBridge

universe v
variable {K : Law} {α γ b : ℝ} {i : Option Stable.Index}
  {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {μ : FM} {X : Paths.Process Ω}

/-- The two marginal identities hold also for μ = 0. -/
theorem original_law (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : orderedWeak i γ P F μ X) (t : ℝ≥0) :
    Measurable (X t) ∧ P.map (X t) = orderedKernel.{v} i hg t μ ∧
      Shift.Transition P F X t (orderedKernel.{v} i hg t) := by
  cases i with
  | none =>
    obtain ⟨W,u,w⟩ := h
    have st := Theory02.WhiteTerminal.whiteStart w
      (SHEClosed.Actual.Regularity.gaussian_paths w)
    exact ⟨w.paths.adapted.measurable,Shift.white_from_state st t,st.state_transition t⟩
  | some a =>
    obtain ⟨D,u,w⟩ := h
    have st := Theory01.JumpTerminal.start w
      (SHEClosed.Actual.Regularity.stable_paths w)
    exact ⟨w.paths.adapted.measurable,Shift.jump_from_state st t,st.state_transition t⟩

/-- At c = 1 this reads the given deterministic initial state. -/
theorem original_focus (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : orderedWeak i γ P F μ X) (k c : ℝ) :
    P.map (fun ω => focus c k 0 (X (1-c).toNNReal ω)) =
      full (orderedKernel.{v} i hg) k c μ := by
  obtain ⟨mx,law,_⟩ := original_law hg h (1-c).toNNReal
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),← law,
    Measure.map_map (focus_meas _ _ _) mx]
  rfl

def OriginalFamily (K : Law) (α γ : ℝ) : Prop :=
  ∀ (i : Option Stable.Index), α = orderedAlpha i →
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P F μ X →
    (∀ t, Shift.Transition P F X t (K t)) ∧
    (∀ c ∈ Ioc (0:ℝ) 1,
      P.map (fun ω => focus c (powerIndex α γ) 0 (X (1-c).toNNReal ω)) =
        full K (powerIndex α γ) c μ)

theorem original_family (hg : 1/α ≤ γ ∧ γ < 1)
    (uniq : ∀ J, actualLaw.{v} J α γ → J = K) : OriginalFamily.{v} K α γ := by
  intro i eq Ω m P pr F rc cp μ X h
  subst α
  rw [← uniq _ (ordered_actual.{v} (i := i) hg)]
  exact ⟨fun t => (original_law (i := i) hg h t).2.2,
    fun c _ => original_focus (i := i) hg h _ c⟩

/-- The real integral is accompanied by its integrability proof. -/
theorem square_real {k C : ℝ} (hc : 0 ≤ C) (sq : shortSquares K k b C)
    {s : ℝ} (hs : s ∈ Icc b 1) (μ : FM) :
    Integrable (fun ν => wide ν ^ 2) (full K k s μ) ∧
      (∫ ν, wide ν ^ 2 ∂full K k s μ) ≤ C * wide μ ^ 2 := by
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  have h := sq s hs μ
  rw [restore_V] at h
  have nn : 0 ≤ᵐ[full K k s μ] (fun ν => wide ν ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have iw : Integrable (fun ν => wide ν ^ 2) (full K k s μ) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (mw.pow_const (2:ℕ)).aestronglyMeasurable nn).mp
        (h.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal iw nn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))] at h
  exact ⟨iw,h⟩

/-- Common constants precede all states and all short ratios. -/
theorem short_all (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    let k := powerIndex α γ
    ∃ K : Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc b 1, ∀ μ : FM,
        Integrable (fun ν => wide ν ^ 2) (full K k s μ) ∧
          (∫ ν, wide ν ^ 2 ∂full K k s μ) ≤ C * wide μ ^ 2) ∧
      (∀ L : ℝ, 0 < L → (region L).Nonempty → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
        ∀ s ∈ Icc b 1, ∀ μ ∈ region L, p ≤ (full K k s μ).real (region M)) ∧
      ∃ η C : ℝ, η ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧ ∀ μ : FM,
        Integrable (fun ν => Unified.Local17.Physical.moment ν 128) (full K k b μ) ∧
        (∫ ν, Unified.Local17.Physical.moment ν 128 ∂full K k b μ) ≤
          C * Unified.Local17.Physical.moment μ 1 ^ (1-η) *
            Unified.Local17.Physical.moment μ 128 ^ η := by
  let k := powerIndex α γ
  obtain ⟨K,a,uniq,ratios⟩ := Group12.common_short_ratios.{v} ha hg
  refine ⟨K,a,original_family hg uniq,fun b hb => ?_⟩
  obtain ⟨⟨C,hC,sq⟩,hits,interp⟩ := ratios b hb
  refine ⟨⟨C,hC,fun s hs => square_real hC sq hs⟩,?_,interp⟩
  intro L hL ne
  obtain ⟨M,p,hM,hp,h⟩ := hits L hL ne
  refine ⟨M,p,hM,hp,fun s hs μ hμ => ?_⟩
  have law := ((actual_states a).1 μ).heat s ⟨hb.1.trans_le hs.1,hs.2⟩
  letI : IsProbabilityMeasure (full K k s μ) := ⟨full_mass k μ law⟩
  exact (ENNReal.toReal_ofReal hp.le).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (h s hs μ hμ))

end SHEUnified.ZoomBridge
end
#check @SHEUnified.ZoomBridge.original_law
#print axioms SHEUnified.ZoomBridge.original_law
#check @SHEUnified.ZoomBridge.original_focus
#print axioms SHEUnified.ZoomBridge.original_focus
#print SHEUnified.ZoomBridge.OriginalFamily
#check @SHEUnified.ZoomBridge.original_family
#print axioms SHEUnified.ZoomBridge.original_family
#check @SHEUnified.ZoomBridge.square_real
#print axioms SHEUnified.ZoomBridge.square_real
#check @SHEUnified.ZoomBridge.short_all
#print axioms SHEUnified.ZoomBridge.short_all
