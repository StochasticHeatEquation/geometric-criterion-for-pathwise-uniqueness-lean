import Unified.Theory12.ReadFubini

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

theorem reads_dominated {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {H : ℕ → ℝ × Ω × ℝ → ℝ} {G : ℝ × Ω × ℝ → ℝ}
    (h : ∀ n, Reads W (X n) (H n))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hm : Measurable G) {B : ℝ × Ω × ℝ → ℝ} (hi : MemLp B 2 (planeNoise P))
    (hb : ∀ n z, ‖H n z‖ ≤ B z)
    (hl : ∀ z, Tendsto (fun n => H n z) atTop (𝓝 (G z))) :
    Reads W Y G := by
  have he (z) : ‖G z‖ ≤ B z :=
    le_of_tendsto (hl z).norm (Eventually.of_forall fun n => hb n z)
  have hf := hi.mono hm.aestronglyMeasurable (ae_of_all _ fun z =>
    (he z).trans (le_abs_self _))
  refine reads_closed h hy hf ?_
  rw [← integral_zero _ ℝ (μ := planeNoise P)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 4 * B z ^ 2)
    (Eventually.of_forall fun n => ((reads_L2 (h n)).sub hf).integrable_sq.aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun z => ?_)
    (hi.integrable_sq.const_mul _) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hb n z) (he z))) 2).trans_eq (by ring)
  · simpa using ((hl z).sub_const (G z)).pow 2

theorem exhaust_integral {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x in Set.Icc (-(n:ℝ)) n, f x) atTop (𝓝 (∫ x, f x)) := by
  let s (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)
  have hs : Monotone s := fun _ _ h => Set.Icc_subset_Icc
    (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have ha : (⋃ n, s n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact Set.mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  have hh := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hs hf.integrableOn
  rwa [ha,setIntegral_univ] at hh

theorem reads_space {X : ℝ → Ω → ℝ} {H : ℝ → ℝ × Ω × ℝ → ℝ}
    (h : ∀ᵐ t ∂volume, Reads W (X t) (H t))
    (hx : Measurable (Function.uncurry X)) (hh : Measurable (Function.uncurry H))
    (ha : Integrable (fun p => (Function.uncurry H p)^2) (volume.prod (planeNoise P)))
    (hy : ∀ᵐ ω ∂P, Integrable (fun t => X t ω))
    (hz : ∀ z, Integrable (fun t => H t z))
    {B : ℝ × Ω × ℝ → ℝ} (hi : MemLp B 2 (planeNoise P))
    (hb : ∀ z, (∫ t, ‖H t z‖) ≤ B z) :
    Reads W (fun ω => ∫ t, X t ω) (fun z => ∫ t, H t z) := by
  let s (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)
  have h' (n : ℕ) : Reads W (fun ω => ∫ t in s n, X t ω) (fun z => ∫ t in s n, H t z) := by
    have : IsFiniteMeasure (volume.restrict (s n)) := by unfold s; infer_instance
    refine reads_ae_integral (ae_restrict_of_ae h) hx hh ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ha.integrableOn
  exact reads_dominated h' (hy.mono fun _ hω => exhaust_integral hω)
    hh.stronglyMeasurable.integral_prod_left'.measurable hi
    (fun n z => (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _)
        (hz z).norm).trans (hb z))) (fun z => exhaust_integral (hz z))

end Unified.Theory12
