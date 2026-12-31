import Actual.WalshRisk

/-! Signed field approximation on the original local clock. Only the deterministic
approximants are capped. The target has no moment assumption on outcome space.
The grid is the existing Actual grid with mesh 1/(m+1) and rows starting at 2.
The omitted rows shrink to time zero by Actual.Limit.tile_limit. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open Metric
variable {E : Type*} [TopologicalSpace E] {a : ℝ} {N K m : ℕ} {c : Node}
    {u : E → Plane → ℝ}

/-- Data determined by the continuous field coordinate, with any Borel
representatives. No evaluation of such representatives at a noise atom. -/
structure Read (a : ℝ) (N : ℕ) (u : E → Plane → ℝ) : Prop where
  lower : 1 ≤ a
  meas : ∀ x, Measurable (u x)
  finite : ∀ x, (∫⁻ z, ‖u x z‖ₑ ^ a ∂Clock.spaceTime N) ≠ ∞
  motion : ∀ x, Tendsto (fun y => gap a N (u y) (u x)) (𝓝 x) (𝓝 0)

def cap (K : ℕ) (y x : ℝ) : ℝ :=
  (span K).indicator (fun _ => min (K:ℝ) (max (-(K:ℝ)) x)) y

def trim (K : ℕ) (f : Plane → ℝ) (z : Plane) := cap K z.2 (f z)

theorem cap_meas {ι : Type*} [MeasurableSpace ι] {x y : ι → ℝ}
    (K : ℕ) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun i => cap K (y i) (x i)) := by
  have h : (fun i => cap K (y i) (x i)) =
      (y ⁻¹' span K).indicator (fun i => min (K:ℝ) (max (-(K:ℝ)) (x i))) := by
    funext i
    by_cases hi : y i ∈ span K <;> simp [cap,hi]
  rw [h]
  exact (measurable_const.min (measurable_const.max hx)).indicator (hy measurableSet_Ioc)

theorem trim_meas {f : Plane → ℝ} (hf : Measurable f) (K : ℕ) :
    Measurable (trim K f) := cap_meas K measurable_snd hf

theorem trim_bound (K : ℕ) (f : Plane → ℝ) (z : Plane) :
    ‖trim K f z‖ ≤ (K:ℝ) := by
  by_cases hz : z.2 ∈ span K
  · rw [trim,cap,indicator_of_mem hz,Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_le_self (Nat.cast_nonneg _)) (le_max_left ..),min_le_left ..⟩
  · simp [trim,cap,hz]

theorem cap_diff (K : ℕ) (y s t : ℝ) : ‖cap K y s - cap K y t‖ ≤ ‖s-t‖ := by
  by_cases h : y ∈ span K
  · rw [cap,cap,indicator_of_mem h,indicator_of_mem h,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [abs_le]
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (s-t),neg_le_abs (s-t)]
  · simp [cap,h]

theorem trim_residual (K : ℕ) (f : Plane → ℝ) (z : Plane) :
    ‖trim K f z - f z‖ ≤ ‖f z‖ := by
  by_cases hz : z.2 ∈ span K
  · rw [trim,cap,indicator_of_mem hz,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) K,
      le_abs_self (f z),neg_le_abs (f z)]
  · simp [trim,cap,hz]

theorem trim_pt (f : Plane → ℝ) (z : Plane) :
    Tendsto (fun K => trim K f z) atTop (𝓝 (f z)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max |z.2| |f z|))] with K hK
  obtain ⟨hy,hx⟩ := max_le_iff.mp hK
  have hz : z.2 ∈ span K := ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  rw [trim,cap,indicator_of_mem hz,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

theorem Read.trim_motion (r : Read a N u) (K : ℕ) (x : E) :
    Tendsto (fun y => gap a N (trim K (u y)) (trim K (u x))) (𝓝 x) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (r.motion x)
    (fun _ => bot_le) fun y => eLpNorm_mono
      ((trim_meas (r.meas y) K).sub (trim_meas (r.meas x) K)).aestronglyMeasurable ?_
  exact fun z => cap_diff K z.2 (u y z) (u x z)

theorem Read.trim_limit (r : Read a N u) (x : E) :
    Tendsto (fun K => gap a N (trim K (u x)) (u x)) atTop (𝓝 0) := by
  refine gap_dct (zero_lt_one.trans_le r.lower) (trim_meas (r.meas x)) (r.meas x)
    (fun z => ‖u x z‖ₑ ^ a) (r.finite x) ?_ (ae_of_all _ (trim_pt (u x)))
  exact fun K => ae_of_all _ fun z => ENNReal.rpow_le_rpow
    (by rw [← ofReal_norm,← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (trim_residual K _ _))
    (zero_le_one.trans r.lower)

theorem Read.cell_cont (r : Read a N u) (hc : c ∈ grid N K m) :
    Continuous (fun x => coeff m c (trim K (u x))) := by
  let μ := (volume : Measure Plane).restrict (past m c)
  have hμ : μ ≤ Clock.spaceTime N := by
    rw [on_strip]
    exact Measure.restrict_mono (supports hc) le_rfl
  have hfin : μ univ ≠ ∞ := by
    rw [show μ = _ from rfl, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  have hi (x) : Integrable (trim K (u x)) μ :=
    ((locallyIntegrable_const (K:ℝ)).mono (trim_meas (r.meas x) K).aestronglyMeasurable
      (ae_of_all _ fun z => (trim_bound K _ z).trans (le_abs_self _))).integrableOn_isCompact
        (isCompact_closedBall ..)
  simp only [coeff,setAverage_eq,smul_eq_mul]
  refine continuous_const.mul ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha := r.lower
  have ht := r.trim_motion K x
  let p := ENNReal.ofReal a
  have hcst : μ univ ^ (1/(1:ℝ≥0∞).toReal - 1/p.toReal) ≠ ∞ := by
    rw [ENNReal.toReal_one,one_div_one,show p.toReal = a from ENNReal.toReal_ofReal (by linarith)]
    exact (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr
      (div_le_self zero_le_one ha)) hfin).ne
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hcst)
  rw [zero_mul] at ht'
  apply tendsto_sub_nhds_zero_iff.mp
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) ?_
  intro y
  have hu := ((hi y).sub (hi x)).aestronglyMeasurable
  change ‖(∫ z, trim K (u y) z ∂μ) - (∫ z, trim K (u x) z ∂μ)‖ₑ ≤ _
  rw [← integral_sub (hi y) (hi x)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (eLpNorm_one_eq_lintegral_eNorm hu).symm.le.trans ?_
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr ha) hu).trans
    (mul_le_mul' (eLpNorm_mono_measure _ hμ) le_rfl)

def approx (N K m : ℕ) (u : E → Plane → ℝ) (x : E) := simple N K m (trim K (u x))

theorem Read.simple_motion (r : Read a N u) (K m : ℕ) (x : E) :
    Tendsto (fun y => gap a N (approx N K m u y) (approx N K m u x)) (𝓝 x) (𝓝 0) := by
  have ha := r.lower
  let w := fun c y => coeff m c (trim K (u y))
  let d := fun c y => (tile m c).indicator (fun _ => w c y - w c x)
  let p := ENNReal.ofReal a
  have h0 := zero_lt_one.trans_le ha
  have ht (c) (hc : c ∈ grid N K m) : Tendsto (fun y => eLpNorm (d c y) p (Clock.spaceTime N))
      (𝓝 x) (𝓝 0) := by
    have hv : (Clock.spaceTime N) (tile m c) ≠ ∞ := by
      rw [Clock.spaceTime,tile,Measure.prod_prod]
      refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le ..)) ?_ <;>
        simp [Real.volume_Ioc]
    have hu : Tendsto (w c) (𝓝 x) (𝓝 (w c x)) := (r.cell_cont hc).continuousAt
    have hl := ENNReal.Tendsto.mul_const (hu.sub (tendsto_const_nhds (x:=w c x))).eNorm
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ 1/p.toReal by positivity) hv).ne)
    simpa only [d,eLpNorm_indicator_const (tile_meas ..).nullMeasurableSet
      (show p ≠ 0 from (ENNReal.ofReal_pos.mpr h0).ne') (show p ≠ ∞ from ENNReal.ofReal_ne_top),
      sub_self,eNorm_zero,zero_mul] using hl
  have hl := tendsto_finsetSum (grid N K m) ht
  simp only [Finset.sum_const_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
  intro y
  have he : simple N K m (trim K (u y)) - simple N K m (trim K (u x)) =
      ∑ c ∈ grid N K m, d c y := by
    ext z
    simp only [Pi.sub_apply,simple,← Finset.sum_sub_distrib,Finset.sum_apply,d,w]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : z ∈ tile m c <;> simp [hz]
  change gap a N (simple N K m (trim K (u y))) (simple N K m (trim K (u x))) ≤ _
  rw [gap,he]
  exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr ha)

theorem Read.net [MeasurableSpace E] [BorelSpace E] (r : Read a N u)
    (μ : Measure E) [IsFiniteMeasure μ] {d η : ℝ≥0∞} (hd : 0 < d) (hη : 0 < η) :
    ∃ K m, μ {x | d ≤ gap a N (u x) (approx N K m u x)} < η := by
  let v := fun K x => trim K (u x)
  have hc (K) (x) := r.trim_motion K x
  have ha := r.lower
  have hd' := ENNReal.half_pos hd.ne'
  have hη' := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK⟩ := small_tail μ N ha (u:=v) hc (v:=u) r.motion r.trim_limit hd' hη'
  have ht (x) : Tendsto (fun m => gap a N (approx N K m u x) (v K x)) atTop (𝓝 0) :=
    simple_gap (zero_lt_one.trans_le ha) (trim_meas (r.meas x) K) (trim_bound K (u x))
      (fun z hz => by simp [trim,cap,hz]) N
  obtain ⟨m,hm⟩ := small_tail μ N ha (u:=fun j => approx N K j u)
    (v:=v K) (fun j => r.simple_motion K j) (hc K) ht hd' hη'
  refine ⟨K,m,lt_of_le_of_lt (measure_mono ?_) ((measure_union_le ..).trans_lt
    ((ENNReal.add_lt_add hm hK).trans_eq (ENNReal.add_halves η)))⟩
  intro x hx
  by_contra hh
  change d ≤ gap a N (u x) (approx N K m u x) at hx
  apply not_lt_of_ge hx
  rw [gap_comm]
  exact lt_of_le_of_lt (gap_tri ha _ _ (v K x) _)
    ((ENNReal.add_lt_add (lt_of_not_ge fun h => hh (Or.inl h))
      (lt_of_not_ge fun h => hh (Or.inr h))).trans_eq (ENNReal.add_halves d))

def estimate (idx : Record) (N K m : ℕ) (u : E → Plane → ℝ) (D : E → ArrayR) (x : E) :=
  productSum idx N K m (trim K (u x)) (D x)

theorem Read.continuous_estimate (r : Read a N u) {D : E → ArrayR} (hd : Continuous D)
    (idx : Record) (K m : ℕ) : Continuous (estimate idx N K m u D) :=
  continuous_finsetSum _ fun _ hc =>
    (r.cell_cont hc).mul ((continuous_apply _).comp hd)

end DotIntegrals.Recorded
end
