import L43.Rows

/-! Passing from a.e. spatial representatives to a representative of
the Bochner integral. The exceptional set can depend on the path. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

theorem integrate_rows {X : ℝ → H} {V : Plane → ℝ} {μ : Measure ℝ} [SFinite μ]
    (h : Integrable X μ) (hm : Measurable V)
    (he : ∀ᵐ s ∂μ, (fun x => V (s,x)) =ᵐ[volume] X s) :
    (fun x => ∫ s, V (s,x) ∂μ) =ᵐ[volume] ⇑(∫ s, X s ∂μ) := by
  classical
  obtain ⟨N,hs,hn,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have ha : ∀ᵐ s ∂μ, s ∈ Nᶜ := by
    rw [ae_iff]
    simpa using h0
  let W : Plane → ℝ := (Prod.fst ⁻¹' Nᶜ).indicator V
  have hw : Measurable W := hm.indicator (measurable_fst hn.compl)
  have e (s : ℝ) : (fun x => W (s,x)) =ᵐ[volume] ⇑(Nᶜ.indicator X s) := by
    by_cases hs' : s ∈ Nᶜ
    · have hv : (fun x => V (s,x)) =ᵐ[volume] X s :=
        of_not_not fun h => hs' (hs h)
      rw [indicator_of_mem hs']
      exact hv.mono fun x hx =>
        (indicator_of_mem (show (s,x) ∈ Prod.fst ⁻¹' Nᶜ from hs') V).trans hx
    rw [indicator_of_notMem hs']
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    exact (indicator_of_notMem (show (s,x) ∉ Prod.fst ⁻¹' Nᶜ from hs') V).trans hx.symm
  have hX : ∫ s, Nᶜ.indicator X s ∂μ = ∫ s, X s ∂μ :=
    integral_congr_ae (ha.mono fun _ hs' => indicator_of_mem hs' _)
  rw [← hX]
  apply EventuallyEq.trans _ (Parametric.integral_ae (h.indicator hn.compl) hw e)
  filter_upwards with x
  exact integral_congr_ae (ha.mono fun s hs' =>
    (indicator_of_mem (show (s,x) ∈ Prod.fst ⁻¹' Nᶜ from hs') V).symm)

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.integrate_rows
