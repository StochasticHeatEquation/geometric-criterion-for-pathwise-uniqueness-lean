import Unified.Local16.WeightedStopRestriction14
import Bare.Replay
import Unified.TailResidual

/- Original power solutions. The first coordinate of the physical output
   is real time. The noise clock always uses a nonnegative time. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Unified.Conv
namespace SHEG14.Physical

variable {Ω E : Type*} {T S : ℝ≥0} {τ : Ω → ℝ≥0}
    {a γ : ℝ} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {H : ℝ≥0 → Ω → ℝ → E}

def stopped [Zero E] (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) :=
  SHEClosed.Actual.clip (fun ω => (τ ω : WithTop ℝ≥0)) H

theorem stopped_clock [NormedAddCommGroup E] (ha : 0 < a) (T : ℝ≥0)
    (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    Tail.clock a 0 T (stopped τ H) ω = Tail.clock a 0 (min T (τ ω)) H ω := by
  have hs : Ioc (0:ℝ) ((min T (τ ω) : ℝ≥0):ℝ) =
      Ioc (0:ℝ) (τ ω) ∩ Ioc (0:ℝ) T := by
    ext s
    simp only [NNReal.coe_min,mem_Ioc,mem_inter_iff,le_min_iff]
    tauto
  unfold Tail.clock
  rw [NNReal.coe_zero,hs,← Measure.restrict_restrict measurableSet_Ioc]
  conv_rhs => rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  have hp : 0 < s.toNNReal := Real.toNNReal_pos.mpr h.1
  by_cases ht : s ≤ (τ ω : ℝ)
  · have hu := Real.toNNReal_le_iff_le_coe.mpr ht
    rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) (τ ω) from ⟨h.1,ht⟩)]
    simp only [stopped,SHEClosed.Actual.clip,hp,WithTop.coe_le_coe,hu,and_self,if_true]
  · have hu : ¬s.toNNReal ≤ τ ω := mt Real.toNNReal_le_iff_le_coe.mp ht
    rw [indicator_of_notMem (show s ∉ Ioc (0:ℝ) (τ ω) from fun h => ht h.2)]
    have hn : ¬(0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0)) :=
      fun h' => hu (WithTop.coe_le_coe.mp h'.2)
    simp only [stopped,SHEClosed.Actual.clip,if_neg hn,eNorm_zero,
      ENNReal.zero_rpow_of_pos ha,lintegral_zero]

theorem stopped_finite [NormedAddCommGroup E] (ha : 0 < a) (τ : Ω → ℝ≥0)
    {ω : Ω} (hf : Tail.clock a 0 T H ω ≠ ∞) :
    Tail.clock a 0 T (stopped τ H) ω ≠ ∞ := by
  rw [stopped_clock ha]
  exact ne_top_of_le_ne_top hf (lintegral_mono_set
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (min_le_left ..))))

theorem atom_factor (T v : ℝ≥0) (z : ℝ) :
    ‖Conv.atom T v z‖ = Real.sqrt (Real.sqrt ((T:ℝ)-v) / Real.sqrt Real.pi) := by
  rw [← Conv.atom_norm_sq T v z,Real.sqrt_sq (norm_nonneg _)]

def energy (T : ℝ≥0) (s : ℝ) :=
  ENNReal.ofReal (Real.sqrt (Real.sqrt ((T:ℝ) - s.toNNReal) / Real.sqrt Real.pi))

theorem integrand_power (ha : 0 < a) (hg : 0 ≤ γ)
    (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) (p : ℝ × ℝ) :
    ‖Conv.integrand T γ u p.1.toNNReal ω p.2‖ₑ ^ a =
      Clock.power u (a*γ) ω p * energy T p.1 ^ a := by
  unfold Conv.integrand Clock.power energy
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),atom_factor,
    ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg,
    ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_mul,mul_comm γ a]

theorem physical_read {M N : ℝ≥0 → Ω → Conv.Space} {w : Restrict.Plane → ℝ}
    {V : Ω → Conv.Space} {ω : Ω} (ht : τ ω ≤ T)
    (hu : Conv.Represents T μ u M ω)
    (he : Restrict.Before τ w (fun ξ => Conv.init T μ + M T ξ)
      (fun ξ => V ξ + N T ξ) ω) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ Restrict.strip (τ ω) →
      (V ω + N T ω : Conv.Space) p = w p * (u p.1.toNNReal ω p.2 : ℝ) := by
  filter_upwards [hu.2.1,he] with p hp hq hs
  have h : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) :=
    ⟨hs.1.1,hs.1.2.le.trans (NNReal.coe_le_coe.mpr ht)⟩
  rw [hq hs,← hp]
  exact congrArg (w p * ·) (indicator_of_mem h _)

theorem stopped_match (τ : Ω → ℝ≥0) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) :
    Restrict.Match T τ (fun _ => 1) (Conv.integrand T γ u)
      (stopped τ (Conv.integrand T γ u)) := by
  have h := Restrict.atom_stop T τ (fun s ω y => (u s ω y : ℝ)^γ)
  intro s hs ht ω z
  simpa only [stopped,SHEClosed.Actual.clip,hs,true_and,WithTop.coe_le_coe,
      Conv.integrand] using h s hs ht ω z

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem stopped_pred [Zero E] [MeasurableSpace E] (hH : Tail.Pred F H)
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Tail.Pred F (stopped τ H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurable_fst (β:=ℝ) (predictable_stochasticInterval ht)) hH measurable_const

theorem actual_energy (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < a) (hg : 0 ≤ γ) (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    Tail.clock a 0 T (stopped τ (Conv.integrand T γ u)) ω =
      ∫⁻ p, Clock.power u (a*γ) ω p * energy T p.1 ^ a ∂Clock.spaceTime (min T (τ ω)) := by
  rw [stopped_clock ha,Tail.prod_clock (Conv.integrand_pred hu T γ)]
  exact lintegral_congr (integrand_power ha hg u T ω)

theorem actual_finite (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < a) (τ : Ω → ℝ≥0)
    (hc : ∀ᵐ ω ∂P, ∀ t, (∫⁻ p, Clock.power u (a*γ) ω p ∂Clock.spaceTime t) < ∞)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a 0 T (stopped τ (Conv.integrand T γ u)) ω ≠ ∞ := by
  filter_upwards [hc] with ω h
  exact stopped_finite ha τ (Conv.integrand_clock hu ha (h T).ne)

end SHEG14.Physical
