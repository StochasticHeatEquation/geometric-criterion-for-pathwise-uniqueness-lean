import QZSlice
import QZPhysical

/-! Landing for the compact family of *physical* deterministic starts.
The larger moment at 256 need not be bounded throughout an arbitrary box.
This argument only uses zoomed copies of the original finite measure. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex positiveBoxes)
open Theory14 (BoundarySolution boundary_zoom_read)
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ k ρ L ε : ℝ} {μ : FM} {H : FM → ℝ}

structure SpectralRead (K : Law) (k ρ : ℝ) (H : FM → ℝ) : Prop where
  meas : Measurable H
  dom : ∀ ν, 0 ≤ H ν ∧ H ν ≤ wide 128 ν
  boxes : Local17.Physical.positiveBoxes H
  eigen : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, unitQ K k s H ν = s^ρ * H ν
  prices : MissPrices K k ρ

theorem split_wide (he : 0 < ε) (_hl : 0 < L)
    (miss : ∀ ν, ¬ hitBox L ν → wide 128 ν ≤ ε * missWeight ν) (ν : FM) :
    wide 128 ν ≤ ε * missWeight ν + L^(1/4:ℝ) * boxRead L ν := by
  by_cases h : hitBox L ν
  · have e : boxRead L ν = 1 := by simp [boxRead,h]
    rw [e,mul_one]
    apply le_add_of_nonneg_of_le (mul_nonneg he.le (missWeightNonneg ν))
    have a : (1+heatMoment ν 1)^(-8:ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (heatMomentNonneg _ _))
        (by norm_num)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (heatMomentNonneg ν 128) (1/4:ℝ)) a).trans
      (Real.rpow_le_rpow (heatMomentNonneg _ _) h.2 (by norm_num))
  have e : boxRead L ν = 0 := by simp [boxRead,h]
  rw [e,mul_zero,add_zero]
  exact miss ν h

theorem balance {d C r U M P : ℝ} (hd : 0 < d) (hc : 0 < C) (hu : 0 < U)
    (major : r * d ≤ d/(2*C) * M + U*P) (bound : M ≤ C*r) :
    (d/2/U) * r ≤ P := by
  have z : d/(2*C) * M ≤ d/2 * r := by
    refine (mul_le_mul_of_nonneg_left bound (show 0 ≤ d/(2*C) by positivity)).trans_eq ?_
    field_simp
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hu).mpr
  nlinarith only [z,major]

/-- The constants are chosen before T, h, x, the noise and the solution. -/
def StartHits (K : Law) (α γ : ℝ) (μ : FM) (ρ : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type v) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete Q]
    (X : Paths.Process Ω) (u : Paths.Field Ω),
    BoundarySolution Q F K α γ μ X u →
    ∀ T x : ℝ, (T,x) ∈ extended → ∀ h : ℝ, 0 < h → h ≤ T →
      c * (h/T)^ρ ≤ ∫ ω, atZoom (boxRead L) X (powerIndex α γ) h T x ω ∂Q

theorem start_hits (hm : μ ≠ 0) (hk : 1/2 ≤ powerIndex α γ)
    (s : SpectralRead K (powerIndex α γ) ρ H) : StartHits.{v} K α γ μ ρ := by
  let k := powerIndex α γ
  obtain ⟨A,ha,_,initial⟩ := initial_box hm k
  obtain ⟨d,hd,below⟩ := s.boxes A ha
  obtain ⟨C,hc,price⟩ := miss_ratio.{v} hm zero_lt_one hk s.prices
  let ε := d/(2*C)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L,hl,off⟩ := boxComplement he
  let U := L^(1/4:ℝ)
  have hu : 0 < U := Real.rpow_pos_of_pos hl _
  refine ⟨L,hl,d/2/U,by positivity,?_⟩
  intro Ω m Q qp F rc cp X u sol T x ht h hh le
  have tp := hh.trans_le le
  have rat : h/T ∈ Ioc (0:ℝ) 1 := ⟨div_pos hh tp,(div_le_one tp).mpr le⟩
  obtain ⟨hx,z,_⟩ := sol.data hm tp
  obtain ⟨iM,bM⟩ := price Ω Q F X u sol T ht.1.1 h hh le x
  let Y := fun ω => zoomState (X (T-h).toNNReal ω) h k x
  have my : Measurable Y := (focusMeas h k x).comp (hx.1.adapted.measurable (i:=(T-h).toNNReal))
  have mf : Measurable (boxRead L) := measurable_const.indicator (box_meas L)
  have iP : Integrable (fun ω => boxRead L (Y ω)) Q := by
    refine (integrable_const (1:ℝ)).mono' (mf.comp my).aestronglyMeasurable (ae_of_all Q fun ω => ?_)
    by_cases p : hitBox L (Y ω) <;> simp [boxRead,p]
  have iH := dominatedObservation hx.1.adapted hx.1.initial hx.2.2.2 s.meas s.dom hh k T x
  have dh : d ≤ H (focus T k x μ) := below (focus T k x μ) (initial (T,x) ht)
  have major : (h/T)^ρ * d ≤
      ε * (∫ ω, atZoom missWeight X k h T x ω ∂Q) + U * (∫ ω, boxRead L (Y ω) ∂Q) := by
    calc
      _ ≤ (h/T)^ρ * H (focus T k x μ) :=
        mul_le_mul_of_nonneg_left dh (Real.rpow_nonneg rat.1.le _)
      _ = ∫ ω, atZoom H X k h T x ω ∂Q := by
        rw [boundary_zoom_read hx z s.meas hh le x,s.eigen _ rat]
      _ ≤ ∫ ω, ε * atZoom missWeight X k h T x ω + U * boxRead L (Y ω) ∂Q :=
        integral_mono iH ((iM.const_mul ε).add (iP.const_mul U))
          (fun ω => (s.dom (Y ω)).2.trans (split_wide he hl off _))
      _ = _ := by rw [integral_add (iM.const_mul ε) (iP.const_mul U),
        integral_const_mul,integral_const_mul]
  exact balance hd hc hu major bM

end Unified.QuantZoom
