import RayProjection

/- Pathwise heat balance for a retained part of a finite Poisson
history. The positive marks only use E. The absorption is unchanged. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

variable {n : ℕ} {a : Index} {A d : ℝ} {T : ℝ≥0} {E : Set ℝ} {σ : Measure Point}
    (L : Limit.Layer a n) (p : Scheme) (μ : FiniteMeasure ℝ)

theorem blockSector (h : Boxes n σ) (me : MeasurableSet E) (T : ℝ≥0) :
    (block E (history n σ T) : Measure Point) = σ.restrict (zone n T E) := by
  change ((clean n σ).restrict (sector n T)).restrict {z | z.2.1 ∈ E} = _
  rw [clean_eq h,Measure.restrict_restrict (show MeasurableSet {z : Point | z.2.1 ∈ E}
    from measurable_snd.fst me)]
  rfl

theorem blockSparse {M : Tape} (h : Sparse M) (E : Set ℝ) : Sparse (block E M) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s,ae_restrict_of_ae e⟩

theorem allSector (h : Boxes n σ) (T : ℝ≥0) :
    (history n σ T : Measure Point) = σ.restrict (zone n T univ) := by
  change (clean n σ).restrict (sector n T) = _
  simp [clean_eq h,zone]

theorem heatSlice (ht : 0 < (T:ℝ)) (hd : 0 < d) (ha : 0 < A) (x : ℝ) :
    Integrable (fun y => heatKernel A (x-y)*HeatStart.evolve μ (T+d) y) := by
  have h := HeatStart.integrable μ (add_pos ht hd)
  refine (h.const_mul (heatKernel A 0)).mono'
    ((((continuous_heatKernel ha).comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul
      h.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero ha _) (HeatStart.nonneg _ _ _)

theorem projectedDrift (hv : Boxes n (Limit.select L (Stable.intensity a))) (hn : p.n = n)
    (hc : p.c = mean L) (M : Tape) (d : ℝ) (T : ℝ≥0) (y : ℝ) :
    p.c * loss (fun s u => cutoff p.A p.n p.ξ p.γ u (field p μ d M s u)) T y =
      Limit.shot ((Limit.select L (Stable.intensity a)).restrict (zone n T univ))
        (strength p (field p μ d M)) T y := by
  rw [hc,← compensator L p μ d M,← allSector hv T]
  symm
  refine shot_sector hv _ ?_ y
  intro z hz
  have h : z.2.1 ∉ Icc (-p.n) p.n ∩ p.A := fun m =>
    hz (hn ▸ (abs_le.mpr m.1) : |z.2.1| ≤ (n:ℝ))
  rw [strength,cutoff,indicator_of_notMem h,zero_mul]

theorem snapshotBalance (hv : Boxes n (Limit.select L (Stable.intensity a))) (hn : p.n = n)
    (hc : p.c = mean L) (hs : Boxes n σ) (sp : Sparse (history n σ T))
    (me : MeasurableSet E) (ht : 0 < (T:ℝ)) (hd : 0 < d) (ha : 0 < A) (x : ℝ) :
    let M := block E (history n σ T)
    HeatStart.evolve (snapshot p μ d T M) A x = HeatStart.evolve μ (A+(T+d)) x +
      (∫ z in zone n T E, ray p μ d M T A x z ∂σ) -
        ∫ z in zone n T univ, ray p μ d M T A x z ∂Limit.select L (Stable.intensity a) := by
  let M := block E (history n σ T)
  have hM : Sparse M := blockSparse sp E
  have h1 := rayProjection p μ d M hs T me ha x
  have h2 := rayProjection p μ d M hv T MeasurableSet.univ ha x
  have mf := (tapeRegular p μ hd hM ht).1.measurable
  dsimp only
  rw [← h1.2,← h2.2,← HeatStart.semigroup μ ha (add_pos ht hd),← integral_add (heatSlice μ ht hd ha x)
    h1.1]
  erw [← integral_sub ((heatSlice μ ht hd ha x).add h1.1) h2.1]
  unfold HeatStart.evolve
  rw [snapshotEq p μ hd hM ht,integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  have eq := finite_solution p μ hd hM ht y
  rw [ENNReal.toReal_ofReal eq.1,smul_eq_mul,mul_comm,eq.2,forcing,
    projectedDrift L p μ hv hn hc M d T,← blockSector hs me T,mul_sub,mul_add]
  rfl

end CriticalGeometry
