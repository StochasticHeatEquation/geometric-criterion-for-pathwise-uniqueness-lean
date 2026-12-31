import Actual.StripCost
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range
variable [F.IsRightContinuous] {C : ℝ≥0∞}

include h in
theorem projected_tail (A : H T →L[ℝ] H T) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C)
    (hp : Paths.PredictableField F.predictable v) {Y : Ω → H T}
    (he : ∀ w : H T, (fun ω => ⟪w,Y ω⟫) =ᵐ[P] D.value (noiseCoord L b γ v w) (T+1:ℕ))
    {l : ℝ} (hl : 0 < l) :
    P {ω | ENNReal.ofReal l < ‖A (Y ω)‖ₑ} ≤
      tailK C * ∫⁻ ω, min 1 (costInt A b γ k v ω / ENNReal.ofReal (l^a)) ∂P := by
  obtain ⟨S,hS,⟨e⟩⟩ := Tail.basis_exists (H T)
  have : Countable S := hS
  refine norm_lift e (fun ω => A (Y ω)) hl ?_
  intro s
  let w := fun i : s => A.adjoint (e i)
  let g := fun i : s => noiseCoord L b γ v (w i)
  have hi (i : s) : Compensated D (g i) (D.value (g i)) :=
    simple_comp D (active_window L b h (test_good (w i)) (test_within (w i)) hp)
  have hz (i : s) (z : Ω × Point) (ht : z.2.1 ≤ 0) : g i z = 0 :=
    noise_zero L b γ v (w i) z fun ht' => ht.not_gt ht'.1
  have ht (i : s) (z : Ω × Point) (ht : (T:ℝ≥0) < z.2.1) : g i z = 0 :=
    noise_zero L b γ v (w i) z fun ht' => ht.not_ge ht'.2
  have hcost (ω : Ω) :
      spent δ (fun z => Real.sqrt (∑ i, g i z ^ 2) / l) ω T ≤
        C * (costInt A b γ k v ω / ENNReal.ofReal (l^a)) := by
    have hm : Measurable (amp A b γ k v ω) := (amp_meas A b γ k hp).comp (f:=fun z : Plane => (ω,z))
      (measurable_const.prodMk measurable_id)
    exact dominated_spent L hc hs (zero_lt_one.trans h.lower) (f:=amp A b γ k v)
      (g:=fun z => Real.sqrt (∑ i, g i z ^ 2)) ω hm
      (fun p => noise_dom e s L A b γ v (ω,p)) hl T
  refine le_trans (measure_mono_ae ?_) (array_tail hi hz ht hc (fun ω => costInt A b γ k v ω / ENNReal.ofReal (l^a)) (T+1:ℕ) hl hcost)
  filter_upwards [ae_all_iff.mpr (fun i : s => he (w i))] with ω hw
  intro hω
  change l^2 < ∑ i ∈ s, ⟪e i,A (Y ω)⟫^2 at hω
  rw [← Finset.sum_finset_coe] at hω
  exact hω.trans_eq (Finset.sum_congr rfl fun i _ => congrArg (· ^ (2:ℕ))
    ((A.adjoint_inner_left (Y ω) (e i)).symm.trans (hw i)))

def momentK (a : ℝ) (C : ℝ≥0∞) := tailK C * ENNReal.ofReal (a/(a-1))

theorem momentK_fin (a : ℝ) (hc : C ≠ ∞) : momentK a C ≠ ∞ :=
  ENNReal.mul_ne_top (tailK_fin hc) ENNReal.ofReal_ne_top

theorem stage_moment (A : H T →L[ℝ] H T) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C) :
    (∫⁻ ω, ‖A (X T uₖ ω - deterministic T μ hk)‖ₑ ∂P) ≤
      momentK a C * ∫⁻ ω, costInt A b γ k uₖ ω ^ (1/a) ∂P := by
  have hp := stage_pred D L μ b hk h.range
  have hm := X_meas T hp (stage_rep D L μ b hk h.range)
  have hcst : Measurable (costInt A b γ k uₖ) :=
    ((amp_meas A b γ k hp).eNorm.pow_const a).lintegral_prod_right'
  have hX : Measurable (fun ω => ‖A (X T uₖ ω - deterministic T μ hk)‖ₑ) :=
    (A.continuous.measurable.comp (hm.sub measurable_const)).eNorm
  simpa only [ENNReal.rpow_one,momentK] using clock_tail_moment P hX hcst zero_lt_one h.lower
    (tailK_fin hc) (fun _ hl => projected_tail D L b h A hc hs hp
      (Y:=fun ω => X T uₖ ω - deterministic T μ hk) (stage_center D L μ b hk h) hl)

end SHEClosed.Actual.Tight
