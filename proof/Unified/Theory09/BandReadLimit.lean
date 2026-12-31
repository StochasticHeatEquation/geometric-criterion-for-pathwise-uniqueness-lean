import Unified.Theory09.ExpComp

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

theorem earlier_meas (M : Measure Point) [SFinite M] {b : Point → ℝ} (hb : Measurable b) :
    Measurable (earlier M b) := by
  let E := {z : ℝ≥0 × Point | z.2.1 < z.1}
  have hm : MeasurableSet E := measurableSet_lt measurable_snd.fst measurable_fst
  have h := (((hb.comp measurable_snd).indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := M)).measurable
  have he : earlier M b = fun t => ∫ p, E.indicator (b ∘ Prod.snd) (t,p) ∂M := by
    funext t
    rw [earlier,← integral_indicator (measurableSet_lt measurable_fst measurable_const)]
    rfl
  rw [he]
  exact h

theorem bandRead_meas (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (hf : Gaussian.IsTest f) :
    ∀ᵐ ω ∂P, ∀ n, Measurable (bandRead D μ X θ γ u f n ω) := by
  obtain ⟨_,_,_,he⟩ := S.equation _ hf
  filter_upwards [he,D.sigmaFinite_ae] with ω hw hN n
  have : SigmaFinite (D.N ω) := hN
  have hb : Integrable (halfDrift X f ω) (heatWindow (θ ω)) :=
    (hw (θ ω)).2.2.1.integrable.const_mul _
  have hu : Measurable (fun p => bandTest a θ γ u f n (ω,p)) :=
    (bandTest_simple S hθ hf n).pred.measurable.comp measurable_prodMk_left
  exact (measurable_const.add (prefix_heat_cont _ hb).measurable).add
    ((earlier_meas (D.N ω) hu).sub (earlier_meas (intensity a) hu))

theorem bandRead_ucp [F.IsComplete P] [F.IsRightContinuous] (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ p : Point,
      0 < p.1 → p.1 ≤ θ ω →
      |bandRead D μ X θ γ u f (j n) ω p.1 - beforeMark X f ω p| ≤ (1/2:ℝ)^n := by
  obtain ⟨j,hj,hu⟩ := ucp_subsequence (P := P) (T := T)
    (f := bandProjection D μ X θ γ u f)
    (g := fun t ω => Gaussian.pair (X (min (θ ω) t) ω) f) (projection_ucp S hθ hf T)
  refine ⟨j,hj,?_⟩
  filter_upwards [hu,S.paths.cadlag,ae_all_iff.mpr fun n => bandRead_left S hθ hf n]
    with ω hw hx hm
  filter_upwards [hw] with n hn p hp hle
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  have hl := ((pair_cont hf).tendsto _).comp (hx.tendsto_nhdsLT_leftLim p.1)
  apply le_of_tendsto (((hm (j n) _).sub hl).abs)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show s < p.1 from hs).le.trans hle
  have h := hn s (hs'.trans (ht ω))
  rw [min_eq_right hs'] at h
  exact h

end Unified.Theory09
