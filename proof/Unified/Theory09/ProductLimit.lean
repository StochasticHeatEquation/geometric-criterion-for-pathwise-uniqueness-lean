import Unified.Theory09.ProductCells
import Unified.Theory09.Contraction

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

omit m in
theorem cells_eval (H : ℝ → ℝ → Ω → ℝ) (k : ℕ) (l r : ℝ) (ω : Ω) :
    cells H k l r ω = cells (fun a b => H a b ω) k l r := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih => simp only [cells,Pi.add_apply,ih]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem correction_limit (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ)
    (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    Tendsto (fun k => ∫ ω, cells (correction X σ f g) k 0 t ω ∂P) atTop (𝓝 0) := by
  intro σ
  obtain ⟨A,ha',hA⟩ := drift_paths S.paths a (2*γ) n T t hf
  obtain ⟨B,hb',hB⟩ := drift_paths S.paths a (2*γ) n T t hg
  have ht := NNReal.coe_nonneg t
  have hh : ∀ᵐ ω ∂P, ∀ l r : ℝ, 0 ≤ l → l ≤ r →
      |correction X σ f g l r ω| ≤ A*B*(r-l)*(r-l) := by
    filter_upwards [hA,hB] with ω h₁ h₂
    intro l r hl hr
    simp only [correction,Pi.mul_apply,Pi.sub_apply,abs_mul]
    exact (mul_le_mul (h₁.2.2 l r hl hr) (h₂.2.2 l r hl hr) (abs_nonneg _)
      (mul_nonneg ha' (sub_nonneg.mpr hr))).trans_eq (by ring)
  have he : (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂P := by simp
  conv_rhs => rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => A*B*t*t)
    (fun k => (product_partition S ha n T t hf hg k ht).2.2.1.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro k
    filter_upwards [hh] with ω hω
    rw [cells_eval,Real.norm_eq_abs]
    refine (cells_bound (C := A*B*t) k ht ?_).trans_eq (by ring)
    intro l r hl hr hrt
    exact (hω l r hl hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha' hb')) (sub_nonneg.mpr hr))
  · filter_upwards [hh] with ω hω
    simp only [cells_eval]
    have hz : (0:ℝ) = (fun _ : ℝ => (0:ℝ)) t - (fun _ : ℝ => (0:ℝ)) 0 := by simp
    conv_rhs => rw [hz]
    refine (cells_limit (H := fun l r => correction X σ f g l r ω) (U := fun _ => 0)
      ht (mul_nonneg ha' hb') ?_)
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro l r hl hr _ hd
    simp only [sub_zero]
    exact (hω l r hl hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (mul_nonneg ha' hb')) (sub_nonneg.mpr hr))

def driftPair (f g : ℝ → ℝ) (ν : FiniteMeasure ℝ) :=
  (1/2:ℝ) * Gaussian.pair ν (deriv (deriv f)) * Gaussian.pair ν g

theorem driftPair_integrable (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    Integrable (fun p => driftPair f g (preState X p)) (stopped P (shapeStop X u a j n T t)) := by
  obtain ⟨B,hB⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  refine ((stopped_test_integrable H ha j n T t (second_test hf)).const_mul (1/2:ℝ)).mul_bdd
    (c := B*n) (stopped_test_integrable H ha j n T t hg).aestronglyMeasurable ?_
  filter_upwards [stopped_state H ha j n T t] with p hp
  exact (Clock.pairing_bound hB _).trans
    (mul_le_mul_of_nonneg_left hp.1 ((norm_nonneg _).trans (hB 0)))

theorem driftCell_limit (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ)
    (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    Tendsto (fun k => ∫ ω, cells (driftCell X σ f g) k 0 t ω ∂P) atTop
      (𝓝 (∫ p, driftPair f g (preState X p) ∂stopped P σ)) := by
  intro σ
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  obtain ⟨A,ha',hA⟩ := drift_paths S.paths a (2*γ) n T t hf
  obtain ⟨B,hb',hB⟩ := read_paths S.paths a (2*γ) n T t hg
  obtain ⟨_,he⟩ := stopped_fubini (shapeStop_time S.paths ha (2*γ) n T t) ht
    (driftPair_integrable S.paths ha (2*γ) n T t hf hg)
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => A*B*t)
    (fun k => (product_partition S ha n T t hf hg k (NNReal.coe_nonneg t)).1.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro k
    filter_upwards [hA,hB] with ω h₁ h₂
    rw [cells_eval,Real.norm_eq_abs]
    refine (cells_bound (C := A*B) k (NNReal.coe_nonneg t) ?_).trans_eq (by ring)
    intro l r hl hr _
    simp only [driftCell,Pi.mul_apply,Pi.sub_apply,abs_mul]
    exact (mul_le_mul (h₁.2.2 l r hl hr) (h₂.2 r) (abs_nonneg _)
      (mul_nonneg ha' (sub_nonneg.mpr hr))).trans_eq (by ring)
  · filter_upwards [hA,hB,S.paths.cadlag] with ω h₁ h₂ hc
    have heq : (∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), driftPair f g (preState X (ω,s))) =
        ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ),
          (1/2:ℝ) * Gaussian.drift X f ω s * readAt X σ g s ω := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Mild.current_eq_left hc)] with s hs h
      rw [readAt,endTime_min ht,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
      unfold driftPair Gaussian.drift
      rw [← show X s.toNNReal ω = preState X (ω,s) from h]
    rw [heq]
    have hd (r : ℝ) : driftAt X σ f r ω = primitive (endTime σ t ω : ℝ)
        (fun s => (1/2:ℝ)*Gaussian.drift X f ω s) r := by
      rcases le_total 0 r with hr|hr
      · exact driftAt_eq ht ω hr
      · simp [driftAt,show endTime σ 0 ω = 0 from le_antisymm (endTime_le ..) bot_le,Real.toNNReal_of_nonpos hr,primitive,
          min_eq_left (hr.trans (NNReal.coe_nonneg (endTime σ t ω))),Ioc_eq_empty_of_le hr]
    simp only [cells_eval,driftCell,Pi.mul_apply,Pi.sub_apply,hd]
    exact cells_drift (NNReal.coe_nonneg _) (show (endTime σ t ω : ℝ) ≤ t from endTime_le σ t ω)
      h₁.1 h₂.1 ha' h₁.2.1

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem initial_gap (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ) :
    productGap P μ X σ f g 0 = Gaussian.pair μ f * Gaussian.pair μ g := by
  have h₀ (ω) : endTime σ 0 ω = 0 := le_antisymm (endTime_le ..) bot_le
  have he (e : ℝ → ℝ) : stoppedProcess (residual μ X e) σ 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [H.initial] with ω hω
    change residual μ X e (endTime σ 0 ω) ω = 0
    simp [h₀,residual,hω]
  have hy : (fun ω => readAt X σ f 0 ω * readAt X σ g 0 ω) =ᵐ[P]
      fun _ => Gaussian.pair μ f * Gaussian.pair μ g := by
    filter_upwards [H.initial] with ω hω
    simp [readAt,h₀,hω]
  unfold productGap
  erw [integral_congr_ae hy,Real.toNNReal_zero,integral_congr_ae ((he f).mul (he g))]
  simp

/-- Product rule on the actual common random window. Both heat drifts
are evaluated at the left state, with the initial product retained. -/
theorem gaussian_product (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ)
    (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    let Y := fun ω => Gaussian.pair (X (endTime σ t ω) ω) f * Gaussian.pair (X (endTime σ t ω) ω) g
    let ν := stopped P σ
    Integrable Y P ∧ Integrable (fun p => driftPair f g (preState X p)) ν ∧
    Integrable (fun p => driftPair g f (preState X p)) ν ∧
    Integrable (fun p => f p.2 * g p.2 * rate u (2*γ) p) (ν.prod volume) ∧
    (∫ ω, Y ω ∂P) - Gaussian.pair μ f * Gaussian.pair μ g =
      (∫ p, driftPair f g (preState X p) ∂ν) + (∫ p, driftPair g f (preState X p) ∂ν) +
      2 * ∫ p, f p.2 * g p.2 * rate u (2*γ) p ∂ν.prod volume := by
  intro σ Y ν
  obtain ⟨_,hi,hc⟩ := contraction_mean S ha n T t (.pure hf hg)
  refine ⟨?_,driftPair_integrable S.paths ha _ n T t hf hg,
    driftPair_integrable S.paths ha _ n T t hg hf,hi,?_⟩
  · have hy := ((coord_data S ha n T t hf).2.2 t).1.integrable_mul
      ((coord_data S ha n T t hg).2.2 t).1
    change Integrable (fun ω => readAt X σ f t ω * readAt X σ g t ω) P at hy
    simp only [readAt,Real.toNNReal_coe] at hy
    exact hy
  · have h := ((driftCell_limit S ha n T t hf hg).add
      (driftCell_limit S ha n T t hg hf)).sub (correction_limit S ha n T t hf hg)
    have he := tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall (fun k =>
        (product_partition S ha n T t hf hg k (NNReal.coe_nonneg t)).2.2.2.symm)))
    rw [sub_zero,initial_gap S.paths] at he
    simp only [productGap,readAt,Real.toNNReal_coe] at he
    rw [hc] at he
    unfold Y ν σ
    linarith

end Unified.Theory09
