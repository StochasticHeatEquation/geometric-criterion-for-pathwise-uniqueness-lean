import Unified.DotTakeover.Group13AbsorbingMild

/-! Physical scaling alone, independent of the normalized clock estimate. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Unified.Local17.Zoom Unified.Local17.Physical Group13.Absorbing
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Unified.Local18

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {α γ : ℝ} {g : Ω → ℝ → ℝ} {u : Paths.Field Ω}
    {c : ℝ≥0 → Ω → ℝ → ℝ} {K : Set ℝ} {B : ℝ}

theorem d_absorbing_physical_rescaling {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
    (hT : 0 < T) (x : ℝ) (ha : 1 < α) (_ha' : α ≤ 2) (hl : 1/α ≤ γ) (hg' : γ < 1)
    (hu : Paths.PredictableField F.predictable u)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hi : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w)
    (hc : Pred F c) (hK : IsCompact K)
    (hc' : ∀ s w y, 0 ≤ c s w y ∧ c s w y ≤ B ∧ (y ∉ K → c s w y = 0))
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (M : ℝ≥0 → Ω → Conv.Space)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w)) :
    let k := powerIndex α γ
    let U := field T k x u
    let c' := scaleSource T k x γ c
    let g' := fun w => scaleStart T k x (g w)
    changed F hT 0 = F 0 ∧
    Paths.PredictableField (changed F hT).predictable U ∧
    Pred (changed F hT) c' ∧
    Measurable[((changed F hT) 0).prod (borel ℝ)] (Function.uncurry g') ∧
    (∀ᵐ w ∂P, Integrable (g' w) ∧ 0 ≤ᵐ[volume] g' w) ∧
    (∃ L, IsCompact L ∧ ∀ s w y, 0 ≤ c' s w y ∧
      c' s w y ≤ (T:ℝ)^(1-k*(1-γ))*B ∧ (y ∉ L → c' s w y = 0)) ∧
    (∀ᵐ w ∂P, (∫⁻ p, Clock.power U (α*γ) w p ∂Clock.spaceTime 1) ≠ ∞) ∧
    (∀ w, heat 1 (g' w) 0 = (T:ℝ)^(-k)*heat T (g w) x) ∧
    (∀ w, poleClock α 1 1 0 γ U w =
      ENNReal.ofReal ((T:ℝ)^(-α*k))*poleClock α T T x γ u w) ∧
    (∀ w, poleClock α 1 1 0 γ U w ≠ ∞ ↔ poleClock α T T x γ u w ≠ ∞) ∧
    (α = 2 → ∀ (Z : WhiteNoise P F)
      (hM : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ u) w ≠ ∞),
      Walsh Z Conv.basis (Conv.integrand_pred hu T γ) hM M →
      (∃ hN N, Walsh (r := 0) (T := 1) (noise Z hT x) Conv.basis
        (Conv.integrand_pred (field_predictable hT k x hu) 1 γ) hN N ∧
        (∀ᵐ w ∂P, AbsorbedAt 1 γ (g' w) c' U w (N 1 w))) ∧
      (∀ (hL : ∀ᵐ w ∂P, clock 2 0 T (pole T x γ u) w ≠ ∞) L,
        Walsh Z b (pole_pred hu T x γ) hL L →
        ∃ hV V, Walsh (r := 0) (T := 1) (noise Z hT x) b (pole_pred (field_predictable hT k x hu) 1 0 γ) hV V ∧
          (∀ᵐ w ∂P, V 1 w = (T:ℝ)^(-k)*L T w))) ∧
    (∀ a : Index, α = a.val → ∀ (D : MarkedPRM a P F) (S : Set Point), MeasurableSet S →
      Jump Conv.basis D (Conv.integrand T γ u) 0 T S M →
      MeasurableSet (zoomBand a T x S) ∧
      zoomBand a T x S = Unified.Local17.Zoom.Jump.rescale a T x '' S ∧
      (∃ N, Jump Conv.basis (Unified.Local17.Zoom.Jump.scaledPRM D hT x)
        (Conv.integrand 1 γ U) 0 1 (zoomBand a T x S) N ∧
        (∀ᵐ w ∂P, AbsorbedAt 1 γ (g' w) c' U w (N 1 w))) ∧
      ((∀ᵐ w ∂P, clock a.val 0 T (pole T x γ u) w ≠ ∞) →
        ∀ L, Jump b D (pole T x γ u) 0 T S L →
        ∃ V, Jump b (Unified.Local17.Zoom.Jump.scaledPRM D hT x)
          (pole 1 0 γ U) 0 1 (zoomBand a T x S) V ∧
          (∀ᵐ w ∂P, ∀ t, V t w = (T:ℝ)^(-k)*L (T*t) w))) ∧
    (∀ (C : ℝ≥0∞) (L V : Ω → ℝ), (∀ᵐ w ∂P, V w = (T:ℝ)^(-k)*L w) →
      (P⁻[fun w => ‖V w‖ₑ | changed F hT 0] ≤ᵐ[P] fun w =>
        C * ENNReal.ofReal (1 + heat 1 (g' w) 0 ^ γ)) →
      (P⁻[fun w => ‖L w‖ₑ | F 0] ≤ᵐ[P] fun w =>
        C * noiseProfile k γ T (heat T (g w) x))) := by
  intro k U c' g'
  have ha' := zero_lt_one.trans ha
  have hg := (one_div_pos.mpr ha').le.trans hl
  have bal : k*(α-α*γ) = (3-α)/2 := Unified.Local17.Rescale.scalingBalance ha' hg'
  refine ⟨changed_zero hT F, field_predictable hT k x hu, scaleSource_pred hT k x γ hc,
    scaleStart_meas (F := F) hT k x h0,
    hi.mono (fun _ hw => ⟨scaleStart_int hT k x hw.1,scaleStart_nonneg hT k x hw.2⟩),
    scaleSource_bounds hT k x γ hK hc', ?_, ?_,
    poleClock_scale hT ha'.le hg bal x u, poleClock_finite_iff hT ha'.le hg bal x u,
    ?_, ?_, ?_⟩
  · filter_upwards [hf] with w hw
    dsimp only [U]
    rw [coefficient_scale hT k x (mul_nonneg ha'.le hg)]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg ha'.le hg) ENNReal.ofReal_ne_top).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)
  · intro w
    simpa only [mul_zero,add_zero,mul_one] using heat_scale_start hT k x (g w) 1 0
  · intro he Z hM j
    subst α
    obtain ⟨N,jn,hn⟩ := physical_white hT x γ hu hg hg' hf j h
    refine ⟨⟨conv_clock_zoom hT k x hu ha' hg hf,N,jn,hn⟩,?_⟩
    intro hL L jl
    obtain ⟨V,jv,hv⟩ := gaussianPole_zoom hu hg hT bal jl
    exact ⟨clock_zoom_finite hu ha'.le hg hT bal hL,V,jv,hv⟩
  · intro a he D S hS j
    subst α
    refine ⟨zoomBand_meas a T x hS,zoomBand_image a hT x S,
      physical_jump hT x γ hu hg hg' hS hf j h,?_⟩
    intro hL L jl
    exact jumpPole_zoom hS hu hg hT bal hL jl
  · intro C L V he hb
    exact unit_return hT k x γ (hi.mono fun _ hw => hw.2) he hb

end Unified.Local18

#check Unified.Local18.d_absorbing_physical_rescaling
#print axioms Unified.Local18.d_absorbing_physical_rescaling
