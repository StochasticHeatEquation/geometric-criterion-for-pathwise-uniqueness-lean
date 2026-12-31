import Unified.DotTakeover.GroupSegmentPrefixTimes

/- Only the observation paths below are stopped. No continuation or
   equation is asserted for their values after the terminal time. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment

variable {Ω : Type*} {X Y : Paths.Process Ω}

def observedToTwo (X : Paths.Process Ω) (t : ℝ≥0) := X (min t 2)

theorem observed_at {t : ℝ≥0} (ht : t ≤ 2) :
    observedToTwo X t = X t := by rw [observedToTwo,min_eq_left ht]

theorem normalized_observed {t : ℝ≥0} (ht : t ≤ 2) (f : ℝ → ℝ≥0∞) :
    Unified.Local16.normalized (observedToTwo X) (observedToTwo Y) t f =
      Unified.Local16.normalized X Y t f := by
  funext w
  simp only [Unified.Local16.normalized,gapState,observed_at ht]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem observed_adapted (h : Adapted F X) : Adapted F (observedToTwo X) :=
  fun t => (h (min t 2)).mono (F.mono (min_le_left t 2)) le_rfl

theorem observed_order (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) :
    ∀ᵐ w ∂P, ∀ t, (observedToTwo Y t w : Measure ℝ) ≤ (observedToTwo X t w : Measure ℝ) :=
  ho.mono fun _ hw t => hw (min t 2) (min_le_right _ _)

theorem observed_law (P : Measure Ω) (X Y : Paths.Process Ω) (d : ℝ) :
    Bias.law P (ratio (observedToTwo X) (observedToTwo Y) d) 2 = biased P X Y d := by
  simp only [biased,Bias.law,ratio,massDifference,observedToTwo,min_self]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a γ d : ℝ} {Z : Driver P F a} {scheme : Scheme a}
    {u y : Paths.Field Ω} {μ ν : FM}

theorem mass_positive_on_window
    (hx : SchemePath Z scheme γ μ X u) (hy : SchemePath Z scheme γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    ∀ᵐ w ∂biased P X Y d, ∀ t ≤ 2, 0 < massDifference X Y w t := by
  let D := ratio (observedToTwo X) (observedToTwo Y) d
  have hm : Martingale D F P := martingale_cap (bias_martingale hx hy d) 2
  have hn := ratio_nonneg (observed_order ho) hd
  have h0 : ∀ᵐ w ∂P, D 0 w = 1 := by
    simpa only [D,ratio,massDifference,observed_at (show (0:ℝ≥0) ≤ 2 from bot_le)] using
      (BiasedShift.scheme_ratio_initial hx hy hd he)
  have hc : ∀ᵐ w ∂P, IsCadlag (fun t => D t w) :=
    (BiasedShift.scheme_massGap_cadlag hx hy).mono fun _ hw =>
      cadlag_cap (hw.continuous_comp (continuous_id.div_const d)) 2
  rw [← observed_law]
  filter_upwards [Bias.positive hm hn hc h0 2] with w hw t ht
  obtain ⟨b,hb,hb'⟩ := hw
  have hl := (hb' t ht).1
  change b ≤ ratio X Y d (min t 2) w at hl
  rw [min_eq_left ht] at hl
  exact (mul_pos hb hd).trans_le ((le_div_iff₀ hd).mp hl)

/-- Under the same terminal tilt, heat conditioning needs no order
    beyond time two. Only the observation-level projection is capped. -/
theorem normalized_heat_on_window
    (hx : SchemePath Z scheme γ μ X u) (hy : SchemePath Z scheme γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) :
    NormalizedHeatInput (biased P X Y d) F X Y := by
  intro s t hst ht E hE f hf
  have hs := hst.le.trans ht
  let U := observedToTwo X
  let V := observedToTwo Y
  let G := gapState U V
  let L := P.restrict E
  have adu : Adapted F U := observed_adapted (path_data hx).adapted
  have adv : Adapted F V := observed_adapted (path_data hy).adapted
  have horder := observed_order ho
  have hm : Martingale (ratio U V d) F P := martingale_cap (bias_martingale hx hy d) 2
  rw [← observed_law,← normalized_observed ht,← normalized_observed hs]
  rw [project_normalized adu adv horder hd hm ht (F.mono hst.le _ hE) hf,
    project_normalized adu adv horder hd hm hs hE (heatBorel_meas _ hf)]
  apply congrArg (fun x : ℝ≥0∞ => (ENNReal.ofReal d)⁻¹ * x)
  have ux := (regularized_bounds hx (le_refl μ.mass)).1.heat
  have uy := (regularized_bounds hy (le_refl ν.mass)).1.heat
  have mx (r) : Measurable (U r) := (adu r).mono (F.le r) le_rfl
  have my (r) : Measurable (V r) := (adv r).mono (F.le r) le_rfl
  have mw (r) : Measurable (G r) := (gap_adapted adu adv horder r).mono (F.le r) le_rfl
  have eq (r) : meanMeasure L (U r) = meanMeasure L (G r) + meanMeasure L (V r) :=
    mean_add_gap (mx r) (my r) (mw r)
      (ae_restrict_of_ae (horder.mono fun _ h => (Measure.sub_add_cancel_of_le (h r)).symm))
  have fy (r) : IsFiniteMeasure (meanMeasure L (V r)) :=
    mean_finite (my r) (uy.martingale.integrable (min r 2)).integrableOn
  have fx : IsFiniteMeasure (meanMeasure L (U s)) :=
    mean_finite (mx s) (ux.martingale.integrable (min s 2)).integrableOn
  have : IsFiniteMeasure (meanMeasure L (G s)) := isFiniteMeasure_of_le (meanMeasure L (U s)) (by
    rw [eq s]
    exact Measure.le_add_right le_rfl)
  have hfs := fy s
  have hft := fy t
  have he : meanMeasure L (U t) = diffuse ((t:ℝ)-s) (meanMeasure L (U s)) := by
    simpa only [L,U,observed_at ht,observed_at hs] using ux.conditional hst hE
  have he' : meanMeasure L (V t) = diffuse ((t:ℝ)-s) (meanMeasure L (V s)) := by
    simpa only [L,V,observed_at ht,observed_at hs] using uy.conditional hst hE
  rw [eq t,eq s,diffuse_add,← he'] at he
  have hk := congrArg (fun ρ => ρ - meanMeasure L (V t)) he
  simp only [Measure.add_sub_cancel] at hk
  change (∫⁻ w, ∫⁻ z, f z ∂(G t w : Measure ℝ) ∂L) =
    ∫⁻ w, ∫⁻ z, heatBorel ((t:ℝ)-s) f z ∂(G s w : Measure ℝ) ∂L
  rw [← mean_lintegral (mw t) hf,hk,diffuse_lintegral _ _ hf]
  exact mean_lintegral (mw s) (heatBorel_meas _ hf)

end Unified.DotTakeover.Segment
