import Unified.DotTakeover.GroupSegmentFromL05

/- The likelihood is capped in time, while both solutions, their
   filtration, their driving noise and their terminal bias stay unchanged. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
open Unified.Local17.Physical (FM)

theorem martingale_cap {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : ℝ≥0 → Ω → ℝ} (h : Martingale D F P) (T : ℝ≥0) :
    Martingale (fun t => D (min t T)) F P where
  stronglyAdapted t := (h.stronglyMeasurable _).mono (F.mono (min_le_left t T))
  condExp_ae_eq {s t} hst := by
    change P[D (min t T) | F s] =ᵐ[P] D (min s T)
    rcases le_total s T with hs|hs
    · rw [min_eq_left hs]
      exact h.condExp_ae_eq (le_min hst hs)
    · rw [min_eq_right hs,min_eq_right (hs.trans hst)]
      rw [condExp_of_stronglyMeasurable (F.le s)
        ((h.stronglyMeasurable T).mono (F.mono hs)) (h.integrable T)]

theorem cadlag_cap {f : ℝ≥0 → ℝ} (h : IsCadlag f) (T : ℝ≥0) :
    IsCadlag (fun t => f (min t T)) where
  isRightContinuous t := by
    change Tendsto (fun u => f (min u T)) (𝓝[>] t) (𝓝 (f (min t T)))
    rcases lt_or_ge t T with ht|ht
    · rw [min_eq_left ht.le]
      refine (h.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with u hu
      exact congrArg f (min_eq_left (show u < T from hu).le).symm
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s:=Ioi t)] with u hu
      exact congrArg f (min_eq_right (ht.trans (show t < u from hu).le)).symm
  tendsto_nhdsLT t := by
    rcases le_or_gt t T with ht|ht
    · obtain ⟨x,hx⟩ := h.tendsto_nhdsLT t
      refine ⟨x,hx.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s:=Iio t)] with u hu
      exact congrArg f (min_eq_left ((show u < t from hu).le.trans ht)).symm
    · refine ⟨f T,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u hu
      exact congrArg f (min_eq_right (show T < u from hu).le).symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d C D x : ℝ} {S : Set ℝ}
    {X Y : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
variable [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}

theorem biased_through_two {scheme : Scheme a}
    (hx : SchemePath Z scheme γ μ X u) (hy : SchemePath Z scheme γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    IsProbabilityMeasure (biased P X Y d) ∧
      ∀ᵐ w ∂biased P X Y d, IsCadlag (massDifference X Y w) ∧
        ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioc (0:ℝ≥0) 2, b ≤ Function.leftLim (massDifference X Y w) t := by
  let D := fun (t : ℝ≥0) => ratio X Y d (min t 2)
  have hM : Martingale D F P := martingale_cap (bias_martingale hx hy d) 2
  have hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ D t w := by
    exact ratio_nonneg (X:=fun t => X (min t 2)) (Y:=fun t => Y (min t 2))
      (ho.mono fun _ hw t => hw (min t 2) (min_le_right _ _)) hd
  have h0 : ∀ᵐ w ∂P, D 0 w = 1 := by
    simpa only [D,min_eq_left (show (0:ℝ≥0) ≤ 2 from bot_le)] using
      (BiasedShift.scheme_ratio_initial hx hy hd he)
  have hc := BiasedShift.scheme_massGap_cadlag hx hy
  have hcD : ∀ᵐ w ∂P, IsCadlag (fun t => D t w) :=
    hc.mono fun _ hw => cadlag_cap (hw.continuous_comp (continuous_id.div_const d)) 2
  have law : Bias.law P D 2 = biased P X Y d := by
    simp only [Bias.law,D,min_self,biased]
  have hQ := Bias.probability hM hn h0 2
  have hpos := Bias.positive hM hn hcD h0 2
  rw [law] at hQ hpos
  refine ⟨hQ,?_⟩
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [hpos,hc.filter_mono ac.ae_le] with w hw hk
  obtain ⟨b,hb,h⟩ := hw
  refine ⟨hk,b*d,mul_pos hb hd,?_⟩
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht.1⟩
  apply ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
  filter_upwards [self_mem_nhdsWithin (s:=Iio t)] with r hr
  have hr' := (show r < t from hr).le.trans ht.2
  have bound := (h r hr').1
  change b ≤ ratio X Y d (min r 2) w at bound
  rw [min_eq_left hr'] at bound
  exact (le_div_iff₀ hd).mp bound

theorem clock_through_two
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    IsProbabilityMeasure (biased P X Y d) ∧
      ∀ᵐ w ∂biased P X Y d, charge a (relative S ξ γ X Y u y) 0 2 w < ∞ := by
  obtain ⟨hQ,hleft⟩ := biased_through_two hx hy ho hd he
  refine ⟨hQ,?_⟩
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  have hg := path_range hx
  filter_upwards [hleft,(upper_energy hx).filter_mono ac.ae_le] with w hw h
  obtain ⟨hc,b,hpos,hl⟩ := hw
  exact (relative_bound (y:=y) hξ hS hb hf hg.1 hg.2 hc hpos hl).trans_lt
    (ENNReal.div_lt_top h.ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne')

end Unified.DotTakeover.Segment
