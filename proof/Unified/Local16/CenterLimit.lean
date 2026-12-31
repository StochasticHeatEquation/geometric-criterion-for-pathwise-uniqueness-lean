import Unified.Local16.HeatLinear

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem center_limit {ν : Measure Ω} [IsProbabilityMeasure ν] {A : Ω → ℝ≥0∞}
    (hm : Measurable A) (hA : (∫⁻ ω, A ω ^ (1/a.val) ∂ν) < ∞)
    {Y : ℕ → ℝ≥0 → Ω → ℝ} (hy : ∀ n, Measurable (Y n T))
    (hw : Measurable (W T)) (hc : Vector.Converges ν T Y W)
    (hb : ∀ n, ∀ t : ℝ, 0 < t → ν {ω | ∃ s ≤ T, t < ‖Y n s ω‖} ≤ layerBound a A ν t)
    (hi : ∀ n, Integrable (Y n T) ν) (hz : ∀ n, (∫ ω, Y n T ω ∂ν) = 0) :
    Integrable (W T) ν ∧ (∫ ω, W T ω ∂ν) = 0 := by
  obtain ⟨φ,_,hφ⟩ := Vector.pair_limit hc hc
  have ht (t : ℝ) (hp : 0 < t) : ν {ω | ∃ s ≤ T, t < ‖W s ω‖} ≤ layerBound a A ν t := by
    apply Vector.max_limit _ (fun n => hb (φ n) t hp) tendsto_const_nhds
    filter_upwards [hφ] with ω hω s hs
    exact (hω s hs).1
  let X := fun n ω => (1/2:ℝ) * Y n T ω
  let Z := fun ω => (1/2:ℝ) * W T ω
  let R := fun n (t : ℝ) => ν {ω | ENNReal.ofReal t < ‖X n ω - Z ω‖ₑ}
  have he (n) {t : ℝ} (hp : 0 < t) :
      R n t = ν {ω | 2*t < ‖Y n T ω - W T ω‖} := by
    unfold R X Z
    simp only [← mul_sub,← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le,norm_mul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹), one_div,lt_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
  have hm' (n) : Measurable (R n) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hω =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hω
  have hb' (n) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), R n t ≤ 2 * layerBound a A ν t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hp
    rw [he n hp,two_mul (layerBound a A ν t)]
    refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add (hb n t hp) (ht t hp)))
    intro ω hω
    change 2*t < ‖Y n T ω - W T ω‖ at hω
    by_cases h : t < ‖Y n T ω‖
    · exact Or.inl ⟨T,le_rfl,h⟩
    · exact Or.inr ⟨T,le_rfl,by linarith [norm_sub_le (Y n T ω) (W T ω)]⟩
  have hf : (∫⁻ t in Ioi (0:ℝ), 2 * layerBound a A ν t) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (layerBound_finite hm hA).ne
  have hl : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => R n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hc (2*t) (mul_pos (by norm_num) hp)) (fun _ => zero_le) (fun n => ?_)
    rw [he n hp]
    exact measure_mono fun _ h => ⟨T,le_rfl,h⟩
  have hv := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun _ => 0) (fun t => 2 * layerBound a A ν t) hm' hb' hf hl
  rw [lintegral_zero] at hv
  have hL : Tendsto (fun n => ∫⁻ ω, ‖X n ω - Z ω‖ₑ ∂ν) atTop (𝓝 0) :=
    hv.congr' (Eventually.of_forall fun n => (Tail.layer_strict
      (P := ν) (((hy n).const_mul (1/2:ℝ)).sub (hw.const_mul (1/2:ℝ))).eNorm).symm)
  have hi' (n) : Integrable (X n) ν := (hi n).const_mul _
  obtain ⟨n,hn⟩ := (hL.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hD : Integrable (X n - Z) ν := ⟨(hi' n).1.sub (hw.const_mul _).aestronglyMeasurable,hn⟩
  have hZ : Integrable Z ν := by simpa only [sub_sub_cancel] using (hi' n).sub hD
  have hlim := tendsto_setIntegral_of_L1 _ hZ.1 (Eventually.of_forall hi') hL Set.univ
  simp only [setIntegral_univ,X,Z,integral_const_mul,hz,mul_zero] at hlim
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  have hW := hZ.const_mul (2:ℝ)
  simp only [Z,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at hW
  exact ⟨hW,by linarith⟩

end Unified.Local16.Control
