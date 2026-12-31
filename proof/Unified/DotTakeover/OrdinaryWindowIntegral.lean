import Unified.DotTakeover.OrdinaryWindowDyadic

noncomputable section
open MeasureTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR

theorem center_cont (μ : FM) {H : ℝ} (hH : 0 < H) : Continuous (HeatStart.evolve μ H) := by
  simpa [ClosedWindow.read,Function.comp_def]
    using (ClosedWindow.read_cont hH 0).comp (continuous_id.prodMk continuous_const : Continuous (fun x : ℝ => (x,μ)))

theorem pass_meas (μ : FM) {H : ℝ} (hH : 0 < H) (B : ℝ) (j : ℕ) :
    MeasurableSet {x | pass μ H B j x} :=
  (measurableSet_le ((center_cont μ hH).measurable.comp (measurable_id.sub_const _)) measurable_const).inter
    (measurableSet_le ((center_cont μ hH).measurable.comp (measurable_id.add_const _)) measurable_const)

theorem first_meas (μ : FM) {H : ℝ} (hH : 0 < H) (B : ℝ) (j : ℕ) :
    MeasurableSet (first μ H B j) := by
  have hprev : MeasurableSet {x : ℝ | ∀ i < j, ¬pass μ H B i x} := by
    have he : {x : ℝ | ∀ i < j, ¬pass μ H B i x} =
        ⋂ i : ℕ, {x : ℝ | i < j → ¬pass μ H B i x} := by ext x; simp
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i < j
    · simp only [hi,true_implies]
      change MeasurableSet {x | pass μ H B i x}ᶜ
      exact (pass_meas μ hH B i).compl
    · simp [hi]
  exact measurableSet_Icc.inter ((measurableSet_le (center_cont μ hH).measurable measurable_const).inter
    ((pass_meas μ hH B j).inter hprev))

theorem exceptional_meas (μ : FM) {H : ℝ} (hH : 0 < H) (R B : ℝ) :
    MeasurableSet (exceptional μ H R B) :=
  measurableSet_Icc.inter ((measurableSet_le (center_cont μ hH).measurable measurable_const).inter
    ((measurableSet_lt measurable_const ((center_cont μ hH).measurable.comp (measurable_id.sub_const _))).union
     (measurableSet_lt measurable_const ((center_cont μ hH).measurable.comp (measurable_id.add_const _)))))

def ordinaryAverage (p : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (4:ℝ≥0∞)⁻¹ * ∫⁻ x in Icc (-2:ℝ) 2, p x

/-- Finite first-passing dyadic integration for one law. Neither the original
start nor its mass is bounded. All terms are actual spatial Lebesgue lengths. -/
theorem finite_dyadic_integral (μ : FM) {H B : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (N : ℕ)
    (p : ℝ → ℝ≥0∞) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (prob : ∀ x, p x ≤ 1)
    (high : ∀ x ∈ Icc (-2:ℝ) 2, B < HeatStart.evolve μ H x → p x ≤ ENNReal.ofReal A)
    (passing : ∀ j ≤ N, ∀ x ∈ first μ H B j, p x ≤ ENNReal.ofReal (w j+E)) :
    ordinaryAverage p ≤ ENNReal.ofReal (4*(A+E)+20/(2:ℝ)^N+
      ∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*w j) := by
  let Q := volume.restrict (Icc (-2:ℝ) 2)
  let rem := (exceptional μ H (2^N) B).indicator (fun _ => (1:ℝ≥0∞))
  let f := fun j : ℕ => (first μ H B j).indicator (fun _ => ENNReal.ofReal (w j))
  have mr : Measurable rem := measurable_const.indicator (exceptional_meas μ hH _ B)
  have mf j : Measurable (f j) := measurable_const.indicator (first_meas μ hH B j)
  have major : ∀ᵐ x ∂Q, p x ≤ ENNReal.ofReal (A+E)+rem x+∑ j ∈ Finset.range (N+1), f j x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    by_cases h : B < HeatStart.evolve μ H x
    · exact (high x hx h).trans (le_trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hE))
        ((le_self_add : ENNReal.ofReal (A+E) ≤ ENNReal.ofReal (A+E)+rem x).trans le_self_add))
    rcases dyadic_cover μ H B N hx (le_of_not_gt h) with hr|⟨j,hj,hfirst⟩
    · have he : rem x = 1 := indicator_of_mem hr _
      rw [he]
      exact (prob x).trans ((le_add_self : (1:ℝ≥0∞) ≤ ENNReal.ofReal (A+E)+1).trans le_self_add)
    · have he : f j x = ENNReal.ofReal (w j) := indicator_of_mem hfirst _
      have hsum : ENNReal.ofReal (w j) ≤ ∑ i ∈ Finset.range (N+1), f i x := by
        rw [← he]
        exact Finset.single_le_sum (f:=fun i => f i x) (fun i _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hp := passing j hj x hfirst
      rw [ENNReal.ofReal_add (hw j) hE] at hp
      refine hp.trans ?_
      rw [add_comm]
      exact add_le_add (le_trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hA)) le_self_add) hsum
  have hQ : Q univ = 4 := by dsimp [Q]; rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]; norm_num
  have hr0 : ∫⁻ x, rem x ∂Q ≤ ENNReal.ofReal (20/(2:ℝ)^N) := by
    exact ((lintegral_indicator_one_le _).trans (Measure.restrict_le_self _)).trans
      (neighbor_exception μ hH hH1 (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  have hs0 (j : ℕ) : ∫⁻ x, f j x ∂Q ≤ ENNReal.ofReal ((40/(2:ℝ)^j)*w j) := by
    have he := lintegral_indicator_const_le (μ:=Q) (first μ H B j) (ENNReal.ofReal (w j))
    change (∫⁻ x, f j x ∂Q) ≤ _ at he
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 40/(2:ℝ)^j)]
    rw [mul_comm]
    refine he.trans ?_
    gcongr
    exact (Measure.restrict_le_self _).trans (first_length μ hH hH1 j)
  have hi := lintegral_mono_ae major
  change (∫⁻ x, p x ∂Q) ≤ ∫⁻ x, (((fun _ : ℝ => ENNReal.ofReal (A+E))+rem) x)+∑ j ∈ Finset.range (N+1), f j x ∂Q at hi
  rw [lintegral_add_left (measurable_const.add mr)] at hi
  simp only [Pi.add_apply] at hi
  rw [lintegral_add_left measurable_const,lintegral_const,hQ,lintegral_finsetSum _ (fun j _ => mf j)] at hi
  have h1 : ENNReal.ofReal (A+E)*4 = ENNReal.ofReal (4*(A+E)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num [mul_comm]
  rw [h1] at hi
  have h2 : ENNReal.ofReal (4*(A+E))+(∫⁻ x, rem x ∂Q)+(∑ j ∈ Finset.range (N+1), ∫⁻ x, f j x ∂Q) ≤
      ENNReal.ofReal (4*(A+E))+ENNReal.ofReal (20/(2:ℝ)^N)+∑ j ∈ Finset.range (N+1), ENNReal.ofReal ((40/(2:ℝ)^j)*w j) :=
    add_le_add (add_le_add le_rfl hr0) (Finset.sum_le_sum (fun j _ => hs0 j))
  have hproof := hi.trans h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hw j)),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 4*(A+E)) (by positivity : 0 ≤ 20/(2:ℝ)^N),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 4*(A+E)+20/(2:ℝ)^N)
      (Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (hw j)))] at hproof
  unfold ordinaryAverage
  exact (mul_le_of_le_one_left (show 0 ≤ ∫⁻ x, p x ∂Q from zero_le) (by norm_num : (4:ℝ≥0∞)⁻¹ ≤ 1)).trans hproof

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.first_meas
#print axioms Unified.DotTakeover.OrdinaryWindowLR.finite_dyadic_integral
