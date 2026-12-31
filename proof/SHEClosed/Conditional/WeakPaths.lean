module

public import SHEClosed.Conditional.Representation

/-! Weak path regularity from dense coordinates and exact masses.
Source: path-recovery-proof.tex, r1986. -/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal CompactlySupported Topology BoundedContinuousFunction
namespace SHEClosed.Conditional
noncomputable section

variable {ι α : Type*} {F : ι → C_c(ℝ, ℝ)}
    {l : Filter α} {μ : α → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}

private theorem approximate_limit (f : FiniteMeasure ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g b : FiniteMeasure ℝ → ℝ,
      Tendsto (fun i => g (μ i)) l (𝓝 (g ν)) ∧
      Tendsto (fun i => b (μ i)) l (𝓝 (b ν)) ∧
      (∀ η, dist (f η) (g η) ≤ b η) ∧ b ν < ε) :
    Tendsto (fun i => f (μ i)) l (𝓝 (f ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,b,hg,hb,he,hs⟩ := h (ε/3) (by positivity)
  filter_upwards [hb.eventually (gt_mem_nhds hs),
    Metric.tendsto_nhds.mp hg (ε/3) (by positivity)] with i hi hi'
  refine (dist_triangle4 _ (g (μ i)) (g ν) _).trans_lt ?_
  rw [dist_comm (g ν)]
  linarith [he (μ i), he ν]

private theorem tendsto_compact_test (hd : DenseTests F)
    (hm : Tendsto (fun i => (μ i).toMeasure.real univ) l (𝓝 (ν.toMeasure.real univ)))
    (hy : ∀ j, Tendsto (fun i => ∫ x, F j x ∂μ i) l (𝓝 (∫ x, F j x ∂ν)))
    (g : C_c(ℝ, ℝ)) :
    Tendsto (fun i => ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν)) := by
  apply approximate_limit (fun η => ∫ x, g x ∂η)
  intro ε hε
  let B := ν.toMeasure.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨j,hj⟩ := hd g (ε/B) (div_pos hε hB)
  refine ⟨fun η => ∫ x, F j x ∂η, fun η => ε/B * η.toMeasure.real univ, hy j,
    hm.const_mul _, fun η => ?_, ?_⟩
  · rw [dist_eq_norm, ← integral_sub g.integrable (F j).integrable]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hj x)
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hB)).trans_eq
      (div_mul_cancel₀ _ hB.ne')

private theorem cutoff_error (ν : FiniteMeasure ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : C_c(ℝ, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      c * (ν.toMeasure.real univ - ∫ x, χ x ∂ν) < ε := by
  have he (n : ℕ) : ∃ χ : C_c(ℝ, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : ℝ, |x| ≤ n → χ x = 1 := by
    obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) isClosed_empty (by simp)
    exact ⟨⟨f,hc⟩,hb,fun x hx => hf (abs_le.mp hx)⟩
  choose χ hb hχ using he
  have ht : Tendsto (fun n => ∫ x, χ n x ∂ν) atTop (𝓝 (∫ _x : ℝ, (1 : ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (χ n).integrable.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
      exact (hb n x).2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
        with n hn using (hχ n x hn).symm
  simp only [integral_const, smul_eq_mul, mul_one] at ht
  have hs := (ht.const_sub (ν.toMeasure.real univ)).const_mul c
  rw [sub_self, mul_zero] at hs
  obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  exact ⟨χ n, hb n, hn⟩

theorem DenseTests.tendsto_weak (hd : DenseTests F)
    (hm : Tendsto (fun i => (μ i).toMeasure.real univ) l (𝓝 (ν.toMeasure.real univ)))
    (hy : ∀ j, Tendsto (fun i => ∫ x, F j x ∂μ i) l (𝓝 (∫ x, F j x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply approximate_limit (fun η => ∫ x, f x ∂η)
  intro ε hε
  obtain ⟨χ,hχ,hs⟩ := cutoff_error ν ‖f‖ hε
  let g : C_c(ℝ, ℝ) :=
    ⟨⟨fun x => f x * χ x, f.continuous.mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩
  refine ⟨fun η => ∫ x, g x ∂η, fun η => ‖f‖ * (η.toMeasure.real univ - ∫ x, χ x ∂η),
    tendsto_compact_test hd hm hy g,
    (hm.sub (tendsto_compact_test hd hm hy χ)).const_mul _, fun η => ?_, hs⟩
  rw [dist_eq_norm, ← integral_sub (f.integrable _) g.integrable]
  have hi := (integrable_const (μ := η.toMeasure) (1 : ℝ)).sub χ.integrable
  have he : ∀ᵐ x ∂η.toMeasure, ‖f x - g x‖ ≤ ‖f‖ * (1 - χ x) := by
    filter_upwards with x
    change ‖f x - f x * χ x‖ ≤ _
    rw [← mul_one_sub, norm_mul, Real.norm_eq_abs (1 - χ x),
      abs_of_nonneg (sub_nonneg.mpr (hχ x).2)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (sub_nonneg.mpr (hχ x).2)
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖f‖) he).trans_eq ?_
  rw [integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) χ.integrable]
  simp

private theorem tendsto_rep (hd : DenseTests F)
    (X : ℝ≥0 → FiniteMeasure ℝ) (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ)
    (hr : ∀ t, Represents F (M t) (fun i => Y i t) (X t))
    (he : ∀ t, (X t).toMeasure.real univ = M t)
    {L : Filter ℝ≥0} {m : ℝ} {y : ι → ℝ}
    (hν : Represents F m y ν) (heν : ν.toMeasure.real univ = m)
    (hm : Tendsto M L (𝓝 m)) (hy : ∀ i, Tendsto (Y i) L (𝓝 (y i))) :
    Tendsto X L (𝓝 ν) := by
  apply hd.tendsto_weak
  · rw [heν]
    exact hm.congr fun t => (he t).symm
  · intro j
    rw [hν.2 j]
    exact (hy j).congr fun t => ((hr t).2 j).symm

theorem weak_paths (hd : DenseTests F)
    (X : ℝ≥0 → FiniteMeasure ℝ) (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ)
    (hm : IsCadlag M) (hy : ∀ i, IsCadlag (Y i))
    (hr : ∀ t, Represents F (M t) (fun i => Y i t) (X t))
    (he : ∀ t, (X t).toMeasure.real univ = M t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ ν : FiniteMeasure ℝ,
      Represents F (Function.leftLim M t) (fun i => Function.leftLim (Y i) t) ν ∧
      ν.toMeasure.real univ = Function.leftLim M t) :
    IsCadlag X := by
  constructor
  · intro t
    exact tendsto_rep hd X M Y hr he (hr t) (he t)
      (hm.isRightContinuous t) (fun i => (hy i).isRightContinuous t)
  · intro t
    rcases (show 0 ≤ t from bot_le).eq_or_lt with ht | ht
    · subst t
      exact ⟨X 0, by simp [nhdsWithin]⟩
    obtain ⟨η,hη,heη⟩ := hl t ht
    exact ⟨η,tendsto_rep hd X M Y hr he hη heη
      (hm.tendsto_nhdsLT_leftLim t) (fun i => (hy i).tendsto_nhdsLT_leftLim t)⟩

theorem weak_continuous (hd : DenseTests F)
    (X : ℝ≥0 → FiniteMeasure ℝ) (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ)
    (hm : Continuous M) (hy : ∀ i, Continuous (Y i))
    (hr : ∀ t, Represents F (M t) (fun i => Y i t) (X t))
    (he : ∀ t, (X t).toMeasure.real univ = M t) :
    Continuous X := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact tendsto_rep hd X M Y hr he (hr t) (he t)
    (hm.tendsto t) (fun i => (hy i).tendsto t)

end
end SHEClosed.Conditional
