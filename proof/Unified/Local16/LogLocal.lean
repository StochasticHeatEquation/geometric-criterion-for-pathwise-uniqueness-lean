import Unified.Local16.HorizonLocal

/-! On the original filtration the corrected logarithm is a true
martingale and locally square integrable for the mass-biased law. -/
open ProbabilityTheory Unified.BridgeScale MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_local [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    IsProbabilityMeasure Q ∧ Martingale L F Q ∧ (∀ᵐ ω ∂Q, L 0 ω = 0) ∧
      Locally (fun Y => ∀ t, MemLp (Y t) 2 Q) F L Q := by
  intro R Z Q L
  obtain ⟨hq,hm,h₀,_⟩ := log_martingale ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  obtain ⟨hs,hmono,hevent,_⟩ := stopped_log_square ha hA hξ hγ hx hy ho hd he T
  have hc : ∀ᵐ ω ∂Q, IsCadlag (fun r => L r ω) :=
    (log_actual ha hA hξ hγ hx hy ho hd he T).mono fun _ h => h.1
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hz : Martingale Z F P := ratio_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu) d
  obtain ⟨q,hq',hqa,hprod⟩ := choose_power a hp hγ.2
  have hpow := ratio_power ha hA hξ hp hγ.2 hx ho hd hq'.le hqa hprod T
  have hpred := relative_driver_pred ha hx hy
  have hinit : ∀ᵐ ω ∂Q, L 0 ω = 0 := by simpa [L] using h₀
  refine ⟨hq,hm,hinit,horizon_local hs hmono hevent hinit ?_ ?_⟩
  · intro r ω
    simp [L]
  intro n t
  let σ := costStop a (driver R) n
  let τ := fun ω => min (σ ω) t
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := (hs n).min_const t
  have hlog : MemLp (fun ω => log (Z (min (τ ω) T) ω)) 2 Q :=
    log_sample hz (ratio_nonneg ho hd) (ratio_paths hx hy d) (ratio_initial hx hy hd he)
      hq' hpow hτ
  have hL : AEStronglyMeasurable (fun ω => L (τ ω) ω) Q :=
    sample_meas (fun r => (hm.1 r).measurable) hc hτ
  let K := fun ω => c₁ a * (amplitudeClock a R 0 (min (τ ω) T) ω).toReal
  have hk : AEStronglyMeasurable K Q := by
    refine (hlog.aestronglyMeasurable.sub hL).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply,L,driftCorrected,K,sub_sub_cancel]
  have hK : MemLp K 2 Q := by
    refine MemLp.of_bound hk (|c₁ a| * ((C a)⁻¹ * (n:ℝ≥0∞)).toReal)
      (ae_of_all _ fun ω => ?_)
    unfold K
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (C_pos a).ne')
      (ENNReal.natCast_ne_top _))
    rw [← recover_clock a hpred]
    exact mul_le_mul_right ((spent_mono _ _ _ ((min_le_left _ _).trans
      (min_le_left _ _))).trans (costStop_bound a (driver R) n ω)) _
  exact hlog.sub hK

end Unified.Local16
