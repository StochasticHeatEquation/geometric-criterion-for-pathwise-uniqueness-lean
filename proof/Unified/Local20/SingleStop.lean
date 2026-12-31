import Unified.Local20.SinglePrefix

/-! Contraction up to a stopping time. The two solutions need only
pathwise square integrability. Localization uses both energy clocks. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
open Past (test cutoff center obs obs_limit)
variable {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Hilbert}
variable {σ : Ω → WithTop ℝ≥0} {W' : Ω → Conv.Space}

open scoped Classical
omit m in
theorem stopped (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (y : Plane) :
    view (stopField τ H) ω y = if Cap.Before (τ ω) y then view H ω y else 0 := by
  by_cases h : Cap.Before (τ ω) y
  · rw [ite_eq_left h]
    exact ite_eq_left (show 0 < y.1.toNNReal ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω from h)
  · rw [ite_eq_right h]
    exact ite_eq_right (show ¬ (0 < y.1.toNNReal ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω) from h)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem prefix_cost {Z U : Ω → Hilbert} (hx : Represents P η X H)
    (hz : Represents P η Z V) (hu : Prefix P τ X Y) (hv : Prefix P τ Z U) :
    energy P η (stopField τ H - stopField τ V) ≤ cost P (Y-U) := by
  apply lintegral_mono_ae
  filter_upwards [hx,hz,hu,hv] with ω x z u v
  rw [Pi.sub_apply,Lp.eNorm_def,sq_norm (Lp.aestronglyMeasurable _)]
  apply lintegral_mono_ae
  filter_upwards [x,z,u,v,Lp.coeFn_sub (Y ω) (U ω)] with y a b h k l
  change ‖w η y * (view (stopField τ H) ω y - view (stopField τ V) ω y)‖ₑ ^ 2 ≤ _
  rw [stopped,stopped]
  by_cases hy : Cap.Before (τ ω) y
  · rw [ite_eq_left hy,ite_eq_left hy,l,Pi.sub_apply,← h hy,← k hy,a,b,mul_sub]
    exact le_rfl
  · simp [hy]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem prefix_mono (h : σ ≤ τ) (p : Prefix P τ X Y) : Prefix P σ X Y := by
  filter_upwards [p] with ω hw
  filter_upwards [hw] with y hy
  exact fun hz => hy ⟨hz.1,hz.2.trans (h ω)⟩

include e in
theorem stopped_unique [Countable κ] (r : Params P F a M B R c S η δ)
    (hτ : IsStoppingTime F τ) (h : Solution d D M S c W H L)
    (k : Solution d D M S c W' V N) (hw : Prefix P τ (base η W) (base η W'))
    (hf : energy P η (stopField τ H) ≠ ∞) (hv : energy P η (stopField τ V) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂slab, Cap.Before (τ ω) y → view H ω y = view V ω y := by
  have p := h.pred.stopField hτ
  have q := k.pred.stopField hτ
  obtain ⟨X,Y,hx,u,j⟩ := prefix_step r hτ h (plain_mem p hf) hw
  have hr : Prefix P τ (base η W') (base η W') :=
    ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl
  obtain ⟨Z,U,hz,v,l⟩ := prefix_step r hτ k (plain_mem q hv) hr
  have hd := energy_sub p hf hv
  have ht := (prefix_cost hx hz u v).trans (diff e r p q hf hv hd j l)
  have he := absorb hd (show (0 : ℝ≥0∞) ≠ ∞ by simp)
    (ht.trans (by rw [mul_zero,add_zero,two_mul]; exact le_self_add))
  rw [mul_zero] at he
  have pd : PredictableField F (stopField τ H - stopField τ V) := Measurable.sub p q
  filter_upwards [zero_ae pd (le_antisymm he bot_le)] with ω hw'
  filter_upwards [hw'] with y hy
  intro hu
  change view (stopField τ H) ω y - view (stopField τ V) ω y = 0 at hy
  rw [stopped,stopped,ite_eq_left hu,ite_eq_left hu] at hy
  exact sub_eq_zero.mp hy

omit [F.IsComplete P] in
theorem stopped_fin (η : ℝ≥0) (p : PredictableField F H) (n : ℕ)
    (h : σ ≤ energyStop H n) (P : Measure Ω) [IsProbabilityMeasure P] :
    energy P η (stopField σ H) ≠ ∞ := by
  let A := stopField (energyStop H n) H
  have pa : PredictableField F A := p.stopField (p.isStoppingTime_energyStop n)
  let K := ((n : ℝ≥0∞) ^ (1/2 : ℝ)) ^ (2 : ℕ)
  have hb : (∫⁻ _ω, K ∂P) ≠ ∞ := by
    rw [lintegral_const,measure_univ,mul_one]
    have hi : (n : ℝ≥0∞) ^ (1/2 : ℝ) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne
    unfold K
    finiteness
  refine ne_top_of_le_ne_top hb (lintegral_mono fun ω => ?_)
  have hc : eLpNorm (view A ω) 2 slab ≤ (n : ℝ≥0∞) ^ (1/2 : ℝ) := by
    rw [Cap.unit_slab,view,Couple.Lip.norm_energy pa]
    exact ENNReal.rpow_le_rpow (Couple.Lip.energy_bound _ _ _ _) (by norm_num)
  refine le_trans ?_ (pow_le_pow_left hc 2)
  rw [sq_norm (density_meas pa ω).aestronglyMeasurable]
  apply lintegral_mono_ae
  filter_upwards [slab_time_ae] with y hy
  by_cases hz : Cap.Before (σ ω) y
  · have hz' : Cap.Before (energyStop H n ω) y := ⟨hz.1,hz.2.trans (h ω)⟩
    simp only [A,stopped,ite_eq_left hz,ite_eq_left hz',← ofReal_norm,norm_mul]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (norm_nonneg _) (w_unit η hy.1))) _
  · simp [stopped,hz]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem eventually_energy (p : PredictableField F H) (hf : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ energyStop H n ω := by
  filter_upwards [hf] with ω hw
  have he := hw.eLpNorm_lt_top
  rw [Cap.unit_slab,view,Couple.Lip.norm_energy p] at he
  have ht : pathEnergy H 1 ω ≠ ∞ := by
    intro hh
    rw [hh,ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hlt⟩ := ENNReal.exists_nat_gt ht
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [← not_lt,energyStop_lt_iff]
  rintro ⟨s,hst,hl⟩
  exact hlt.not_ge ((Nat.cast_le.mpr hi).trans (hl.le.trans (pathEnergy_mono _ _ hst.le)))

include e in
theorem before_unique [Countable κ] (r : Params P F a M B R c S η δ)
    (hτ : IsStoppingTime F τ) (h : Solution d D M S c W H L)
    (k : Solution d D M S c W' V N) (hw : Prefix P τ (base η W) (base η W')) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂slab, Cap.Before (τ ω) y → view H ω y = view V ω y := by
  let γ := fun n ω => min (τ ω) (min (energyStop H n ω) (energyStop V n ω))
  have hs (n) : IsStoppingTime F (γ n) :=
    hτ.min ((h.pred.isStoppingTime_energyStop n).min (k.pred.isStoppingTime_energyStop n))
  have eq (n) := stopped_unique e r (hs n) h k
    (prefix_mono (fun _ => min_le_left ..) hw)
    (stopped_fin η h.pred n (fun _ => (min_le_right ..).trans (min_le_left ..)) P)
    (stopped_fin η k.pred n (fun _ => (min_le_right ..).trans (min_le_right ..)) P)
  filter_upwards [ae_all_iff.mpr eq,eventually_energy h.pred h.mem,
    eventually_energy k.pred k.mem] with ω he h1 h2
  obtain ⟨n,hn,hn'⟩ := (h1.and h2).exists
  filter_upwards [he n,slab_time_ae] with y hy ht
  intro hu
  have hle : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)
  exact hy ⟨hu.1,le_min hu.2 ((WithTop.coe_le_coe.mpr hle).trans (le_min hn hn'))⟩

end Unified.Local20.Single
