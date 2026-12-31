import DotBias6.LogRatio
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open SheTheorem
variable {K H J : Theory05.Walsh.Field Ω} {ω : Ω} {T : ℝ≥0}

def band (s t : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (s:ℝ) t)).prod volume

theorem slab_split (hst : s ≤ t) : slab t = slab s + band s t := by
  unfold slab band
  rw [← Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst),
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,Measure.add_prod]

theorem band_eq (p : PredictableField F K) (hst : s ≤ t)
    (hf : pathEnergy K t ω ≠ ∞) :
    Integrable (fun z => readAt K ω z ^ 2) (band s t) ∧
    realEnergy K t ω - realEnergy K s ω = ∫ z, readAt K ω z ^ 2 ∂band s t := by
  have hi := (memLp_two_iff_integrable_sq (read_meas p ω).aestronglyMeasurable).mp
    ((read_two p t ω).mpr hf)
  rw [slab_split hst,integrable_add_measure] at hi
  refine ⟨hi.2,?_⟩
  change energy K t ω - energy K s ω = _
  rw [energy_eq p,energy_eq p,slab_split hst,integral_add_measure hi.1 hi.2,add_sub_cancel_left]

def SlopeOn (T : ℝ≥0) (q b z : ℝ≥0 → ℝ) : Prop :=
  ∀ s t, s ≤ t → t ≤ T → ∀ ε : ℝ, 0 ≤ ε →
    (∀ r ∈ Icc s t, |z r - z s| ≤ ε) →
    |z s * (q t - q s) - (b t - b s)| ≤ ε * (q t - q s)

theorem energy_slope (p : PredictableField F K) (j : PredictableField F J)
    (hf : pathEnergy K T ω ≠ ∞) (hg : pathEnergy J T ω ≠ ∞)
    {z : ℝ≥0 → ℝ} (he : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ y ∂volume,
      J r.toNNReal ω y ^ 2 = z r.toNNReal * (K r.toNNReal ω y)^2) :
    SlopeOn T (fun r => realEnergy K r ω) (fun r => realEnergy J r ω) z := by
  intro s t hst ht ε hε ho
  obtain ⟨hi,hi'⟩ := band_eq p hst (ne_top_of_le_ne_top hf (pathEnergy_mono _ _ ht))
  obtain ⟨hj,hj'⟩ := band_eq j hst (ne_top_of_le_ne_top hg (pathEnergy_mono _ _ ht))
  rw [hi',hj',← integral_const_mul,← integral_const_mul,← integral_sub (hi.const_mul _) hj]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (((hi.const_mul _).sub hj).abs) (hi.const_mul _) ?_)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · have hst' : Ioc (s:ℝ) t ⊆ Ioc (0:ℝ) T :=
      Ioc_subset_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono_set _ hst') he] with r hr h
    have hr' : r.toNNReal ∈ Icc s t := by
      rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)]
      exact ⟨hr.1.le,hr.2⟩
    filter_upwards [h] with y hy
    change |z s * (K r.toNNReal ω y)^2 - (J r.toNNReal ω y)^2| ≤ ε * (K r.toNNReal ω y)^2
    rw [hy,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (K r.toNNReal ω y)),abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (ho _ hr') (sq_nonneg _)
  · exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.mul ((read_meas p ω).pow_const 2)).sub ((read_meas j ω).pow_const 2)))
      (measurable_const.mul ((read_meas p ω).pow_const 2))

theorem SlopeOn.clip {f g z : ℝ≥0 → ℝ} (h : SlopeOn T f g z)
    {v : WithTop ℝ≥0} (hv : v ≤ ↑T) :
    Slope (fun r => f (timeCap v r)) (fun r => g (timeCap v r)) (fun r => z (timeCap v r)) := by
  intro s t hst ε he ho
  have ht : timeCap v t ≤ T := WithTop.coe_le_coe.mp (by rw [cap_coe];exact (min_le_right ..).trans hv)
  refine h _ _ (cap_mono v hst) ht ε he ?_
  intro r hr
  have hr' : (r : WithTop ℝ≥0) ≤ v :=
    (WithTop.coe_le_coe.mpr hr.2).trans (by rw [cap_coe];exact min_le_right ..)
  have hrt : r ≤ t := hr.2.trans (WithTop.coe_le_coe.mp (by rw [cap_coe];exact min_le_left ..))
  by_cases hs : s ≤ r
  · have hi : timeCap v r = r := WithTop.coe_injective (by rw [cap_coe,min_eq_left hr'])
    simpa only [hi] using ho r ⟨hs,hrt⟩
  · have hi : r = timeCap v s := hr.1.antisymm' (WithTop.coe_le_coe.mp (by
      rw [cap_coe]; exact le_min (WithTop.coe_le_coe.mpr (not_le.mp hs).le) hr'))
    rw [hi,sub_self,abs_zero]; exact he

#print axioms energy_slope
#print axioms SlopeOn.clip
end DotBias6.LogGrid
