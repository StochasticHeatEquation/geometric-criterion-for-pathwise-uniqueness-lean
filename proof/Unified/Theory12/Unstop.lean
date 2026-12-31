import Unified.Theory12.StopMoment

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable [F.IsRightContinuous] [F.IsComplete P] {T ξ γ : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {W : WhiteNoise P F}
    {u : ℝ≥0 → Ω → ℝ → ℝ}

omit [F.IsComplete P] [IsProbabilityMeasure P] in
theorem stopped_converges (T : ℝ) (hu : PredictableField F u) (hi : LocallySquareIntegrable P u) :
    ∀ᵐ z ∂planeNoise P, Tendsto
      (fun k => frame T (stopField (energyStop u k) u) z ^ 2) atTop (𝓝 (frame T u z ^ 2)) := by
  have hh : ∀ᵐ z ∂planeNoise P, Tendsto (fun k => energyStop u k z.2.1) atTop (𝓝 ⊤) :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (hi.isLocalizingSequence hu).tendsto_top)
  filter_upwards [hh] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz.eventually (lt_mem_nhds (WithTop.coe_lt_top z.1.toNNReal))] with k hk
  by_cases ht : z.1 ∈ Set.Ioo 0 T
  · simp only [frame_value,ite_eq_left ht,stopField]
    rw [ite_eq_left (show 0 < z.1.toNNReal ∧
      (z.1.toNNReal : WithTop ℝ≥0) ≤ energyStop u k z.2.1 from
        ⟨Real.toNNReal_pos.mpr ht.1,hk.le⟩)]
  · simp only [frame_value,ite_eq_right ht]

theorem unstop_moment (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : PredictableField F u) (hi : LocallySquareIntegrable P u) (hl : LocalLine W μ T ξ γ u) :
    MemLp (frame T u) 2 (planeNoise P) := by
  have hh := ((dampCost_limit hT).const_mul 2).mul_const (lipSq ξ γ)
  rw [mul_zero,zero_mul] at hh
  obtain ⟨η,hη,hm⟩ := ((eventually_ge_atTop 0).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hb (k : ℕ) : (∫ z, frame T (stopField (energyStop u k) u) z ^ 2 ∂planeNoise P) ≤
      (4 * ∫ p, initialHeat μ T p ^ 2) / weight η T := by
    have hh' := absorb_row hT hξ hg hg' hη hm (hu.stopField (hu.isStoppingTime_energyStop k))
      (frame_stop_L2 T hu k) (stopped_rows hT hξ hg hg' hu hl k)
    simpa only [energy,weight,zero_mul,neg_zero,Real.exp_zero,one_mul] using hh'
  apply (memLp_two_iff_integrable_sq (window_pred T hu).measurable_zeroExtend.aestronglyMeasurable).mpr
  exact (fatou_bound (fun k => (frame_stop_L2 T hu k).integrable_sq)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _) (stopped_converges T hu hi)
    tendsto_const_nhds (Eventually.of_forall hb)).1

omit [IsFiniteMeasure μ] in
theorem unstop_line (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hl : LocalLine W μ T ξ γ u) : lineMild W μ T ξ γ u := by
  filter_upwards [hl,ray_sections hT hu (burn_L2 hξ hg hg' hi)] with p hp hj
  exact fun ht => unclip_read (hp ht) (ray_causal T ξ γ u p) hj

theorem gaussian_field_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : Lattice Ω} {M : Primitives Ω} (h : ∀ n, CellLaw W μ T ξ γ (X n) (M n))
    (hu : PredictableField F u) (hi : LocallySquareIntegrable P u) (hl : LocalLine W μ T ξ γ u) :
    MemLp (frame T u) 2 (planeNoise P) ∧
    (∀ n, MemLp (frame T (cellField (X n))) 2 (planeNoise P)) ∧
    Tendsto (fun n => ∫ z, (frame T (cellField (X n)) z - frame T u z)^2 ∂planeNoise P)
      atTop (𝓝 0) := by
  have he := unstop_moment hT hξ hg hg' hu hi hl
  exact ⟨he,driven_limit hT hξ hg hg' h hu he (unstop_line hT hξ hg hg' hu he hl)⟩

end Unified.Theory12
