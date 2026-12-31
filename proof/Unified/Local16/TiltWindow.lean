import Unified.Local16.HeatStop

/-! A single finite-window mask for both compensators and every coordinate.
The mask depends on the vector amplitude, not on the projected coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E} {g : Ω × Point → ℝ}

def masked (a : Index) (H : Ω × Point → E) (g : Ω × Point → ℝ) (n : ℕ) :=
  {z | z.2 ∈ (exhaustion a n).carrier ∧ ‖H z‖ ≤ (n:ℝ)}.indicator g

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem thin_eventually (a : Index) (H : Ω × Point → E) (z : Ω × Point) :
    ∀ᶠ n in atTop, z.2 ∈ (exhaustion a n).carrier ∧ ‖H z‖ ≤ (n:ℝ) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
  filter_upwards [eventually_ge_atTop n,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖H z‖)] with k hk hu
  exact ⟨monotone_spanningSets _ hk hn,hu⟩

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem masked_approx (a : Index) (h : Pred F H) (hg : MarkedPredictable F g)
    {B : ℝ} (hd : ∀ z, ‖g z‖ ≤ B * ‖H z‖) (hB : 0 ≤ B) :
    Approx a F g (masked a H g) := by
  constructor
  · intro n
    refine ⟨?_,⟨B*n,?_⟩,exhaustion a n,?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
      have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
        (ht.comp measurable_fst).prodMk measurable_snd
      unfold Pred at h
      unfold MarkedPredictable at hg ⊢
      exact hg.indicator ((hp (exhaustion a n).measurable).inter
        (measurableSet_le h.norm measurable_const))
    · intro z
      unfold masked indicator
      split_ifs with hz
      · exact (hd z).trans (mul_le_mul_of_nonneg_left hz.2 hB)
      · rw [norm_zero]; positivity
    · intro z hz
      simp [masked,hz]
  · intro n z
    unfold masked indicator
    split_ifs <;> simp
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [thin_eventually a H z] with n hn using (indicator_of_mem hn g).symm

theorem thin_correction_limit (a : Index) (hm : Measurable H) (ω : Ω)
    {b : Point → ℝ} (hb : Measurable b) (ν : Measure Point)
    (hi : Integrable (fun p => b p • H (ω,p)) ν) :
    Tendsto (fun n => ∫ p, b p • thin a H n (ω,p) ∂ν) atTop
      (𝓝 (∫ p, b p • H (ω,p) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence _ ?_ hi.norm ?_ ?_
  · intro n
    have ht : Measurable (thin a H n) := hm.indicator
      ((measurable_snd (exhaustion a n).measurable).inter
        (measurableSet_le hm.norm measurable_const))
    exact (hb.smul (ht.comp (measurable_prodMk_left (x := ω)))).aestronglyMeasurable
  · intro n
    filter_upwards with p
    rcases thin_cases a H n (ω,p) with e|e <;> simp [e]
  · filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [thin_eventually a H (ω,p)] with n hn
    rw [thin,indicator_of_mem hn]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] m in
theorem masked_eq (a : Index) (R : E →L[ℝ] ℝ) (n : ℕ) {z : Ω × Point}
    (he : g z = R (H z)) : masked a H g n z = R (thin a H n z) := by
  unfold masked thin indicator
  split_ifs <;> simp [he]

variable {P : Measure Ω} [IsProbabilityMeasure P] {T t : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem window_identity [CompleteSpace E] (D : MarkedPRM a P F) (R : E →L[ℝ] ℝ)
    (b : Ω × Point → ℝ) (n : ℕ) (ω : Ω) (ht : t ≤ T)
    (he : ∀ p : Point, 0 < p.1 → p.1 ≤ T → g (ω,p) = R (H (ω,p)))
    (hz : ∀ᵐ p ∂D.N ω, p.1 ≠ 0)
    (hi : IntegrableOn (fun p => thin a H n (ω,p)) (before T) (D.N ω))
    (hj : IntegrableOn (fun p => (1+b (ω,p)) • thin a H n (ω,p)) (before T) (intensity a))
    (hk : IntegrableOn (fun p => b (ω,p) • thin a H n (ω,p)) (before T) (intensity a)) :
    D.value (masked a H g n) t ω =
      R (compensated a D.N (fun z => 1+b z) (thin a H n) t ω +
        ∫ p in before t, b (ω,p) • thin a H n (ω,p) ∂intensity a) := by
  have hs : before t ⊆ before T := fun _ hp => le_trans hp ht
  have h₁ := hi.mono_set hs
  have h₂ := hj.mono_set hs
  have h₃ := hk.mono_set hs
  unfold MarkedPRM.value raw compensated
  have ha (x y z : E) : x-y+z = x-(y-z) := by abel
  rw [ha,← integral_sub h₂ h₃,map_sub, ← R.integral_comp_comm h₁]
  erw [← R.integral_comp_comm (h₂.sub h₃)]
  refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [ae_restrict_mem (before_meas t),ae_restrict_of_ae hz] with p hp hp'
    exact masked_eq a R n (he p (pos_of_ne_zero hp') (hs hp))
  · filter_upwards [ae_restrict_mem (before_meas t),ae_restrict_of_ae (no_fixed_time a 0)]
      with p hp hp'
    simp only [Pi.sub_apply,add_smul,one_smul,add_sub_cancel_right]
    exact masked_eq a R n (he p (pos_of_ne_zero hp') (hs hp))

end Unified.Local16.Vector
