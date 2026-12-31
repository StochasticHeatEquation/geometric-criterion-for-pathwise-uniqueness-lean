import Unified.DotTakeover.GroupSegmentMeas
import Unified.DotTakeover.GroupSegmentMoments

/- Filtration-indexed output for bias-prefix. The terminal sigma algebra of
   one factor is the initial sigma algebra for the next coarser interval. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

variable [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
    {A : ℝ≥0 → Ω → ℝ}

/-- Conversion for a conditional-probability version of the one-window input.
    The event must be measurable under the original ambient sigma algebra. -/
theorem shift_of_conditional [IsProbabilityMeasure Q]
    (h : ∀ (r : ℝ≥0) (s δ D : ℝ), 0 < s → δ ∈ Ioc (0:ℝ) 1 → (r:ℝ)+s*δ ≤ 2 →
      D ∈ Icc (31+δ) 34 → ∀ x : ℝ, 1 ≤ x →
      let E := {w | x * δ^c * (1 + (A (along r s δ) w - A r w))^K <
        swing (fun q => zoomB Y k r s D q w) 0 δ / (1 + zoomB Y k r s D 0 w)}
      MeasurableSet E ∧ Q[E.indicator (fun _ => (1:ℝ)) | F r] ≤ᵐ[Q]
        (fun _ => C*x^(-p)*δ^p)) :
    Shift Q F Y A k c p K C := by
  intro r s δ D hs hd he hu x hx G hG
  obtain ⟨hm,ht⟩ := h r s δ D hs hd he hu x hx
  exact event_of_conditional (F.le r) hm hG ht

def fourth (f : Ω → ℝ) (e : ℝ) (w : Ω) : ℝ := (f w ^ e)^4

structure Result (Q : Measure Ω) (F : Filtration ℝ≥0 m)
    (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ)
    (k c p K C : ℝ) (J l : ℕ) : Prop where
  measurable : Measurable[F (v J (l-1))] (factor Y A k c K J l)
  history : ∀ x : ℝ, 1 ≤ x → ∀ G, MeasurableSet[F (v J l)] G →
    Q.real ({w | x < factor Y A k c K J l w} ∩ G) ≤ unitCost C p * x^(-p) * Q.real G
  conditional : ∀ x : ℝ, 1 ≤ x →
    Q[({w | x < factor Y A k c K J l w}.indicator (fun _ => (1:ℝ))) | F (v J l)] ≤ᵐ[Q]
      fun _ => unitCost C p * x^(-p)
  moment : ∀ e : ℝ, 0 < 4*e → 4*e < p →
    Integrable (fourth (factor Y A k c K J l) e) Q ∧
    Q[fourth (factor Y A k c K J l) e | F (v J l)] ≤ᵐ[Q] fun _ =>
      price (unitCost C p) p (4*e)

/-- The fourth moment bound restricted to an arbitrary event of the past. -/
theorem Result.moment_event [IsProbabilityMeasure Q] (r : Result Q F Y A k c p K C J l)
    {e : ℝ} (he : 0 < 4*e) (hp : 4*e < p) {G : Set Ω} (hG : MeasurableSet[F (v J l)] G) :
    (∫ w in G, fourth (factor Y A k c K J l) e w ∂Q) ≤
      Q.real G * price (unitCost C p) p (4*e) := by
  obtain ⟨hi,ht⟩ := r.moment e he hp
  have h : (∫ w in G, Q[fourth (factor Y A k c K J l) e | F (v J l)] w ∂Q) ≤
      (∫ _ in G, price (unitCost C p) p (4*e) ∂Q) :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const _) (ae_restrict_of_ae ht)
  rw [setIntegral_condExp (F.le _) hi hG,integral_const,measureReal_restrict_apply_univ,
    smul_eq_mul] at h
  exact h

theorem transfer [IsProbabilityMeasure Q] [F.IsComplete P]
    (ha : Adapted F Y) (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (had : Adapted F A)
    (hs : Shift Q F Y A k c p K C) (hp : 0 < p) (hC : 0 ≤ C)
    (_hl : 1 ≤ l) (hj : l ≤ J) : Result Q F Y A k c p K C J l := by
  have hm : Measurable[F (v J (l-1))] (factor Y A k c K J l) := factor_meas ha hc had
  have hm' := hm.mono (F.le _) le_rfl
  have he (x : ℝ) (hx : 1 ≤ x) (G) (hG : MeasurableSet[F (v J l)] G) :=
    factor_event hs hp hC hj hx hG
  refine ⟨hm,he,fun x hx => tail_conditional (F.le _) hm' x _ (he x hx),?_⟩
  intro e he₀ he'
  have hg : 0 ≤ unitCost C p := mul_nonneg hC
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hp).le))
  have hx (w : Ω) : 0 ≤ factor Y A k c K J l w := zero_le_one.trans (one_le w)
  have eq : fourth (factor Y A k c K J l) e =
      fun w => factor Y A k c K J l w ^ (4*e) := by
    funext w
    rw [fourth,← Real.rpow_mul_natCast (hx w)]
    norm_num [mul_comm]
  rw [eq]
  exact moment_conditional (F.le _) hm' hx hg he₀ he' he

omit m in
theorem swing_le_factor (hi : i ∈ Finset.Ico 1 l)
    {w : Ω} (hd : 0 ≤ Δ A J l w) :
    numerator Y k J l i w ≤ factor Y A k c K J l w *
      ((1 + B Y k J i (v J l) w) * frac i l ^ c * (1 + Δ A J l w)^K) := by
  have hB := B_nonneg Y k J i (v J l) w
  have hδ := (frac_mem i l).1
  have h : score Y A k c K J l i w ≤ factor Y A k c K J l w := by
    by_contra! e
    exact lt_irrefl _ ((factor_lt_iff (one_le w) w).mpr ⟨i,hi,e⟩)
  exact (div_le_iff₀ (by positivity :
    0 < (1+B Y k J i (v J l) w) * frac i l ^ c * (1+Δ A J l w)^K)).mp h

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.transfer
#print axioms Unified.DotTakeover.Segment.swing_le_factor
