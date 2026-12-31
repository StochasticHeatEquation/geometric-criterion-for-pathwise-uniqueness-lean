import Unified.DotTakeover.Survival.G19BTriple

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group19
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {x u z : ℝ≥0 → Ω → ℝ → ℝ≥0} {α j : ℝ}

theorem clock_domination (ha : 0 < α) (hj : 1 ≤ j)
    (mx : Measurable (fun p : (ℝ × Ω) × ℝ => x p.1.1.toNNReal p.1.2 p.2))
    (mv : Measurable (fun p : (ℝ × Ω) × ℝ =>
      u p.1.1.toNNReal p.1.2 p.2 + z p.1.1.toNNReal p.1.2 p.2))
    (add : ∀ T : ℝ≥0, ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ y ∂volume,
      x s.toNNReal w y = u s.toNNReal w y + z s.toNNReal w y)
    (cost : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      (∫⁻ q, (x q.1.toNNReal w q.2 : ℝ≥0∞)^j
        ∂(volume.restrict (Ioc (0:ℝ) T)).prod volume) < ∞) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      (∫⁻ q, (rootAmp α j (u q.1.toNNReal w q.2) (z q.1.toNNReal w q.2) : ℝ≥0∞)^α
        ∂(volume.restrict (Ioc (0:ℝ) T)).prod volume) < ∞ := by
  let M := fun T : ℝ≥0 => (volume.restrict (Ioc (0:ℝ) T)).prod (volume : Measure ℝ)
  filter_upwards [cost,ae_all_iff.mpr (fun n : ℕ => add n)] with w hw hd T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have sub : M T ≤ M n :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl
  refine lt_of_le_of_lt (lintegral_mono' sub le_rfl) ?_
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hw n)
  have m : Measurable (fun q : ℝ × ℝ => ((q.1,w),q.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have eq : ∀ᵐ q ∂M n,
      x q.1.toNNReal w q.2 = u q.1.toNNReal w q.2 + z q.1.toNNReal w q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mx.comp m) (mv.comp m))).mpr (hd n)
  filter_upwards [eq] with q he
  rw [he]
  exact amp_upper ha hj _ _

theorem mixed_rate_integrable {S : Type*} [MeasurableSpace S] {W : Measure S}
    {x u z : S → ℝ≥0} {f : S → ℝ}
    (hj : 1 ≤ j) (mf : Measurable f) (nf : 0 ≤ f)
    (mu : Measurable u) (mz : Measurable z)
    (sum : ∀ᵐ q ∂W, x q = u q + z q)
    (h : Integrable (fun q => f q ^ α * (x q : ℝ)^j) W) :
    Integrable (fun q => f q ^ α * (mix j (u q + z q) (u q) : ℝ)^j) W := by
  have mv := NNReal.continuous_coe.measurable.comp (mix_meas (mu.add mz) mu j)
  refine h.mono_nonneg (((mf.pow_const α).mul (mv.pow_const j)).aestronglyMeasurable)
    (ae_of_all _ fun q => mul_nonneg (Real.rpow_nonneg (nf q) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) ?_
  filter_upwards [sum] with q hq
  change f q ^ α * (mix j (u q + z q) (u q) : ℝ)^j ≤ f q ^ α * (x q : ℝ)^j
  rw [hq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
    (mix_le hj _ _) (zero_le_one.trans hj)) (Real.rpow_nonneg (nf q) _)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.clock_domination
#print axioms SHEUnified.Group19.clock_domination
#check @SHEUnified.Group19.mixed_rate_integrable
#print axioms SHEUnified.Group19.mixed_rate_integrable
