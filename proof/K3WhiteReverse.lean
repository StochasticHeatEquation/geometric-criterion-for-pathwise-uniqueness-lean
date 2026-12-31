import K3Smoothed
open CriticalGeometry

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]


open Theory05.Walsh
set_option maxHeartbeats 370000
theorem negative_product {f : AbsorptionSign.Test} (nf : ∀ x, 0 ≤ f x)
    (T δ : ℝ≥0) (u : Paths.Field Ω) (γ : ℝ) (w : Ω) (z : ℝ × ℝ) :
    Theory05.Walsh.Shift.Vector.product (Tail.window 0 T (pole T 0 γ u))
      (control f δ) w z ≤ 0 := by
  simp only [Theory05.Walsh.Shift.Vector.product,readAt,smul_eq_mul]
  apply mul_nonpos_of_nonpos_of_nonneg
  · simp only [control,kernel,timeWindow,Pi.neg_apply]
    split_ifs <;> try exact le_rfl
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (nf _))
    simp
  unfold Tail.window
  split
  · exact mul_nonneg (heatKernel_nonneg _ _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  exact le_rfl

theorem repr_white {H : ℝ≥0 → Ω → ℝ → ℝ} {M : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ph : Tail.Pred F H}
    {h : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {basis : HilbertBasis ι ℝ ℝ}
    (j : Tail.Walsh W basis ph h M) :
    ∃ (J : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0),
      J 0 =ᵐ[P] (fun _ => 0) ∧
      (∀ᵐ w ∂P, ∀ s, Tendsto (fun r => J r w) (𝓝[>] s) (𝓝 (J s w))) ∧
      IsLocalizingSequence F σ P ∧
      (∀ n, Martingale (stoppedProcess J (σ n)) F P) ∧
      (∀ᵐ w ∂P, ∀ s, M s w = J s w) := by
  obtain ⟨p,l,e⟩ := j.scalarize (1:ℝ)
  obtain ⟨cont,hz,_,_,hm⟩ := localIntegral_spec W p l
  let J := fun t w => Real.sqrt 2 * localIntegral W p l t w
  refine ⟨J,energyStop _,ae_of_all _ (fun w => by unfold J; rw [congrFun hz w]; exact mul_zero _),?_,l.isLocalizingSequence p,
    fun n => (hm n).smul (Real.sqrt 2),?_⟩
  · refine ae_of_all _ fun w s => ?_
    have c : Continuous (fun r => J r w) := continuous_const.mul (cont.1 w)
    exact c.continuousWithinAt

  filter_upwards [e] with w hw s
  have eq := hw s
  rw [Real.inner_apply,one_mul] at eq
  exact eq
#print axioms repr_white
theorem reversed_white {Q : Measure Ω} [IsProbabilityMeasure Q]
    (sol : Gaussian.Solution W γ μ X u)
    (b T δ : ℝ≥0) (ht : δ < T) {f : AbsorptionSign.Test}
    (sf : HasCompactSupport (⇑f)) (nf : ∀ x, 0 ≤ f x)
    [(later F b).IsComplete Q] (V : WhiteNoise Q (later F b))
    (hq : Q ≪ P) (hv : V.value = Noise.value (Unified.Shift.white W b) (control f δ)) :
    ∃ (J : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0),
      J 0 =ᵐ[Q] (fun _ => 0) ∧
      (∀ᵐ w ∂Q, ∀ s, Tendsto (fun r => J r w) (𝓝[>] s) (𝓝 (J s w))) ∧
      IsLocalizingSequence (later F b) σ Q ∧
      (∀ n, Martingale (stoppedProcess J (σ n)) (later F b) Q) ∧
      (∀ s ≤ δ, ∀ᵐ w ∂Q, heatMoment (X (b+s) w) ((T:ℝ)-s) ≤
         heatMoment (X b w) T + J s w) := by
  let basis : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  have ht' := lt_of_le_of_lt (show (0:ℝ≥0) ≤ δ from bot_le) ht
  have hu : Paths.PredictableField (later F b).predictable (after b u) :=
    Unified.Shift.field (τ:=fun _ => b) (isStoppingTime_const F b) sol.paths.predictable
  have ph := pole_pred hu T 0 γ
  have h := pole_finite sol b T ht' 0
  obtain ⟨M,hM⟩ := Tail.walsh_exists basis (Unified.Shift.white W b) ph h
  obtain ⟨N,j,hN⟩ := transfer (Unified.Shift.white W b) V basis f.continuous sf hq hv ph h hM
  obtain ⟨J,σ,hz,rc,hsq,hm,e⟩ := repr_white j
  refine ⟨J,σ,hz,rc,hsq,hm,?_⟩
  intro s hs
  filter_upwards [hq.ae_le (smoothed_white sol b T ht' s (hs.trans_lt ht) basis hM),hN,e]
    with w hw hn he
  have eq := he s
  rw [hw,(hn s).2,eq]
  apply add_le_add le_rfl
  rw [smul_eq_mul]
  apply add_le_of_nonpos_right
  apply mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
  apply integral_nonpos
  exact negative_product nf T δ (after b u) γ w
#print axioms negative_product
#print axioms reversed_white
end SHEUnified.K3.White