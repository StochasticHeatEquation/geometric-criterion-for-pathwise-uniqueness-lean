import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEUnified.Group12.Slice

theorem tail_union {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (lt : τ < 1)
    {ε : ℝ≥0∞} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (bad : ℕ → Set Ω),
      (∀ n, P (bad n) ≤ ENNReal.ofReal (A * τ^n)) →
      P {ω | ∃ n ≥ N, ω ∈ bad n} ≤ ε := by
  let b (n : ℕ) := ENNReal.ofReal (A * τ^n)
  have fin : (∑' n, b n) ≠ ∞ := by
    unfold b
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hτ lt).mul_left A)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨N,hN⟩ := ((ENNReal.tendsto_sum_nat_add b fin).eventually (ge_mem_nhds ep)).exists
  refine ⟨N,?_⟩
  intro Ω m P bad bound
  refine le_trans (measure_mono (t := ⋃ j, bad (j+N)) ?_)
    ((measure_iUnion_le _).trans ((tsum_le_tsum fun j => bound (j+N)).trans hN))
  rintro ω ⟨n,hn,h⟩
  exact mem_iUnion.mpr ⟨n-N,by simpa only [Nat.sub_add_cancel hn] using h⟩

theorem small_grid {r η : ℝ} (hr : 0 < r) (ur : r < 1) (hp : 0 < η) (N : ℕ) :
    ∃ n ≥ N, (r^(n+1)/(1-r) + r^n) + r^(n+1)/(1-r) < η := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le ur
  have he := (ht.comp (tendsto_add_atTop_nat 1)).div_const (1-r)
  have hb := (he.add ht).add he
  simp only [Function.comp_def,zero_div,zero_add] at hb
  exact ((eventually_ge_atTop N).and (hb.eventually (gt_mem_nhds hp))).exists

/-- A local L1 bound controls the measure difference on every
    measurable subset at once. -/
theorem dominate (u v : ℝ → ℝ≥0) (mv : Measurable v) :
    let D := volume.withDensity (fun x => ENNReal.ofReal |(u x:ℝ)-(v x:ℝ)|)
    volume.withDensity (fun x => (u x:ℝ≥0∞)) ≤
      D + volume.withDensity (fun x => (v x:ℝ≥0∞)) := by
  dsimp only
  rw [← withDensity_add_right _ (show Measurable (fun x => (v x : ℝ≥0∞)) by fun_prop)]
  apply withDensity_mono
  filter_upwards with x
  change (u x:ℝ≥0∞) ≤ ENNReal.ofReal |(u x:ℝ)-(v x:ℝ)| + (v x:ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal (p := v x),
    ← ENNReal.ofReal_add (abs_nonneg _) (v x).coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))


def densityError (u v : ℝ → ℝ≥0) :=
  (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal |(u x:ℝ)-(v x:ℝ)|)

lemma densityError_eq (u v : ℝ → ℝ≥0) :
    densityError u v = densityError v u := by
  unfold densityError
  exact withDensity_congr_ae (ae_of_all _ fun x => by dsimp only; rw [abs_sub_comm])

lemma densityError_bound {u v : ℝ → ℝ≥0} {R ε : ℝ}
    (h : ∀ x ∈ Icc (-R) R, |(u x:ℝ)-(v x:ℝ)| ≤ ε) :
    densityError u v (Icc (-R) R) ≤ ENNReal.ofReal ε * volume (Icc (-R) R) := by
  rw [densityError,withDensity_apply _ measurableSet_Icc]
  have b : (∫⁻ _x in Icc (-R) R, ENNReal.ofReal ε) =
      ENNReal.ofReal ε * volume (Icc (-R) R) := by
    rw [lintegral_const,Measure.restrict_apply_univ]
  refine (lintegral_mono_ae ?_).trans_eq b
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact ENNReal.ofReal_le_ofReal (h x hx)

lemma densityError_limit {u : ℕ → ℝ → ℝ≥0} {v : ℝ → ℝ≥0} (R : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (-R) R, |(u n x:ℝ)-(v x:ℝ)| ≤ ε) :
    Tendsto (fun n => densityError (u n) v (Icc (-R) R)) atTop (𝓝 0) := by
  have c : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * volume (Icc (-R) R)) (𝓝 0) (𝓝 0) := by
    have hv : volume (Icc (-R) R) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using ((ENNReal.continuous_mul_const hv).comp ENNReal.continuous_ofReal).tendsto (0:ℝ)
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,fun b hb => ?_⟩
  obtain ⟨ε,pε,l⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((c.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [h ε pε] with n hn
  exact (densityError_bound hn).trans_lt l


theorem uniform_averages {S : Set ℝ} (hs : IsCompact S) (R : ℝ)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) {M ε : ℝ}
    (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      μ Sᶜ = 0 → μ.real univ ≤ M → (∀ x, Integrable (f x) μ) →
      ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, dist x y < δ →
      |(∫ z, f x z ∂μ) - ∫ z, f y z ∂μ| ≤ ε := by
  let η := ε/(M+1)
  have hp : 0 < η := by unfold η; positivity
  have c := (isCompact_Icc (a := -R) (b := R) |>.prod hs).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,pd,h⟩ := Metric.uniformContinuousOn_iff.mp c η hp
  refine ⟨δ,pd,?_⟩
  intro μ pr sup mass fi x hx y hy close
  rw [← integral_sub (fi x) (fi y)]
  have ae : ∀ᵐ z ∂μ, z ∈ S := by
    rw [ae_iff]
    exact sup
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae ((fi x).sub (fi y)).abs (integrable_const η) ?_).trans ?_)
  · filter_upwards [ae] with z hz
    have hh := h (x := (x,z)) ⟨hx,hz⟩ (y := (y,z)) ⟨hy,hz⟩
      (by simpa [Prod.dist_eq] using close)
    rw [Real.dist_eq] at hh
    exact hh.le
  rw [integral_const,smul_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (mass.trans (le_add_of_nonneg_right zero_le_one)) hp.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : M+1 ≠ 0))

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.tail_union
#print axioms SHEUnified.Group12.Slice.tail_union
#check SHEUnified.Group12.Slice.small_grid
#print axioms SHEUnified.Group12.Slice.small_grid
#check SHEUnified.Group12.Slice.dominate
#print axioms SHEUnified.Group12.Slice.dominate
#check SHEUnified.Group12.Slice.densityError_bound
#print axioms SHEUnified.Group12.Slice.densityError_bound
#check SHEUnified.Group12.Slice.densityError_limit
#print axioms SHEUnified.Group12.Slice.densityError_limit
#check SHEUnified.Group12.Slice.uniform_averages
#print axioms SHEUnified.Group12.Slice.uniform_averages
