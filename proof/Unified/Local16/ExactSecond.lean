import Unified.Local16.Window
import Unified.Local16.LogSecond

/-! Equality follows by comparing the orthogonal-grid lower bound for
the actual squared jumps and the exponential upper bound. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem clock_increment {s t : ℝ≥0} (hst : s ≤ t)
    {R : Ω → ℝ≥0 → ℝ → ℝ} {Q : Measure Ω} {B : Set Ω}
    (hfin : ∀ᵐ ω ∂Q, amplitudeClock a R 0 t ω < ∞)
    (hi : ∀ r ≤ t, Integrable (fun ω => (amplitudeClock a R 0 r ω).toReal) Q) :
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    ENNReal.ofReal (∫ ω in B, K t ω - K s ω ∂Q) =
      ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q := by
  intro K
  have h : ∀ᵐ ω ∂Q.restrict B,
      0 ≤ K t ω - K s ω ∧ ENNReal.ofReal (K t ω - K s ω) = amplitudeClock a R s t ω := by
    apply ae_restrict_of_ae
    filter_upwards [hfin] with ω hw
    have he := clock_sum a R hst ω
    rw [he] at hw
    obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp hw
    unfold K
    rw [he,ENNReal.toReal_add h₁.ne h₂.ne,add_sub_cancel_left,ENNReal.ofReal_toReal h₂.ne]
    exact ⟨ENNReal.toReal_nonneg,rfl⟩
  rw [ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun ω => K t ω - K s ω) (Q.restrict B) from
      ((hi t le_rfl).sub (hi s hst)).integrableOn) (h.mono fun _ he => he.1)]
  exact lintegral_congr_ae (h.mono fun _ he => he.2)

theorem log_two [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    ∀ t, MemLp (L t) 2 Q := by
  intro R Z Q L t
  have h₀ := (log_martingale ha hA hξ hγ hx hy ho hd he T).2.2.1
  have hi := (log_second ha hA hξ hγ hx hy ho hd he
    (show (0:ℝ≥0) ≤ min t T from bot_le) (min_le_right ..) MeasurableSet.univ).1
  rw [Measure.restrict_univ] at hi
  refine hi.ae_eq (h₀.mono fun ω h => ?_)
  rw [h,sub_zero]

theorem exact_second [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    (∫ ω in B, (L t ω - L s ω)^2 ∂Q) = c₂ a * ∫ ω in B, K t ω - K s ω ∂Q := by
  intro R Z Q L K
  have hs := hst.trans ht
  obtain ⟨hq,hm,_,hi,_⟩ := log_martingale ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let U := fun r => L (min r T)
  have hc : ∀ᵐ ω ∂Q, IsCadlag (fun r => U r ω) :=
    (log_actual ha hA hξ hγ hx hy ho hd he T).mono fun _ h => h.1
  have h₂ := log_two ha hA hξ hγ hx hy ho hd he T
  have hlow := mesh_lower D hac hm (fun r _ => h₂ r) hc hst hb
  have hj := ((log_variation ha hA hξ hγ hx hy ho hd he T).1 _ (window_pred hb t)).2
  have hB := F.le _ _ hb
  rw [window_jumps D _ s ht,window_clock a _ s ht,lintegral_indicator hB,
    lintegral_indicator hB] at hj
  have hfin : ∀ᵐ ω ∂Q, amplitudeClock a R 0 t ω < ∞ := by
    have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
    have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
    filter_upwards [relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hw
    exact (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hw.1
  have heq := clock_increment (B := B) hst hfin (fun r hr => hi r (hr.trans ht))
  have hpos := (log_constants a).1.le.trans (log_constants a).2
  refine le_antisymm (log_second ha hA hξ hγ hx hy ho hd he hst ht hb).2 ?_
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω => sq_nonneg _)).mp
  rw [ENNReal.ofReal_mul hpos,heq]
  have h' := hj.symm.le.trans hlow
  simp only [min_eq_left hs,min_eq_left ht] at h'
  exact h'

end Unified.Local16
