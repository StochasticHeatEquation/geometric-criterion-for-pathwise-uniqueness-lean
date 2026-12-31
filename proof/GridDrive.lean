import GridFlow

/-! Additive response to an arbitrary predictable L² forcing on the given W.
The resulting integral equation holds simultaneously at every time. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B : ℝ × Ω × ℝ → ℝ}

structure AllDriven (W : WhiteNoise P F) (μ : Measure ℝ) (B : ℝ × Ω × ℝ → ℝ)
    (X J : ℝ≥0 → Ω → sites n → ℝ) : Prop extends Driven W μ B X J where
  full : ∀ ω T, HeatPath (1/n) T (seed n μ) (fun s => X s ω) (fun s => J s ω) 0

theorem matrix_read (G : Matrix (sites n) (sites n) ℝ) {f : Ω → sites n → ℝ}
    (h : ∀ j, Measurable (fun ω => f ω j)) (i : sites n) :
    Measurable (fun ω => (G *ᵥ f ω) i) := by
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_const (a := G i j)).mul (h j)

theorem adapted_flow (x : sites n → ℝ) (a : ∀ i, Adapted F (fun t ω => J t ω i))
    (h : ∀ ω i, Continuous (fun t => J t ω i)) (i : sites n) :
    Adapted F (fun t ω => evolveGrid x (fun s => J s ω) t i) := by
  intro t
  let : MeasurableSpace Ω := F t
  have hc (j) : Measurable (fun ω => moving x (fun s => J s ω) t j) := by
    let R (s : ℝ) (ω : Ω) := forcingPath (fun r => J (min r t) ω) s j
    have hm : Measurable (Function.uncurry R) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun ω =>
        force_cont (J := fun r => J (min r t) ω)
          (fun k => (h ω k).comp (continuous_id.min continuous_const)) j) ?_
      intro s
      exact matrix_read (semigroup n (-s)) (f := fun ω => massOp n *ᵥ J (min s.toNNReal t) ω)
        (matrix_read (massOp n) (f := J (min s.toNNReal t)) (fun v =>
          (a v (min s.toNNReal t)).mono (F.mono (min_le_right _ _)) le_rfl)) j
    have he : (fun ω => moving x (fun s => J s ω) t j) =
        fun ω => x j + ∫ s in Ioc (0:ℝ) t, R s ω := by
      funext ω
      rw [moving,intervalIntegral.integral_of_le t.coe_nonneg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro s hs
      have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp only [R,forcingPath,min_eq_left hs']
    rw [he]
    exact measurable_const.add (hm.stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Ioc (0:ℝ) t))).measurable
  change Measurable (fun ω => (semigroup n t *ᵥ moving x (fun s => J s ω) t) i + J t ω i)
  exact (matrix_read (semigroup n t) (f := fun ω => moving x (fun s => J s ω) t) hc i).add (a i t)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem tile_primitive (W : WhiteNoise P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (p : PredictableField F H) (hi : MemLp (zeroExtendField H) 2 (planeNoise P)) (i : sites n) :
    ∃ M : ℝ≥0 → Ω → ℝ, Adapted F M ∧ (∀ ω, Continuous (fun t => M t ω)) ∧
      (∀ ω, M 0 ω = 0) ∧ ∀ s : ℝ, Reads W (M s.toNNReal)
        (fun z => before s z.1 (tileIn i (zeroExtendField H) z)) := by
  have q := restrict_pred p i
  have hj : MemLp (zeroExtendField (restrictSite i H)) 2 (planeNoise P) := by
    rw [restrict_eq]
    exact tile_mem i hi
  have hl := mem_local_field q hj
  have h := localIntegral_spec W q hl
  obtain ⟨Y,_,hy,hc⟩ := exists_continuous_integral_martingale W q hj
  have he (t) := (hy t).trans (integralProcess_ae W q hj t).symm
  have hh := localIntegral_eq_continuous_version W q hl hj hc he
  refine ⟨_,h.2.2.1.adapted,h.1.1,fun ω => congrFun h.2.1 ω,fun s => ?_⟩
  exact window_read q hj (EventuallyEq.of_eq (restrict_eq i H).symm) s
    (EventuallyEq.trans (hh.mono fun ω hw => hw s.toNNReal) (he s.toNNReal))

theorem all_driven (W : WhiteNoise P F) (μ : Measure ℝ) (n : ℕ)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (p : PredictableField F H)
    (hi : MemLp (zeroExtendField H) 2 (planeNoise P)) :
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, AllDriven W μ (zeroExtendField H) X J := by
  choose M a h hz hm using fun i : sites n => tile_primitive W p hi i
  let L := fun s ω i => M i s ω
  let Y := fun t ω => evolveGrid (seed n μ) (fun s => L s ω) t
  have hc (ω i) : Continuous (fun t => L t ω i) := h i ω
  have e (ω T) := evolve_heat (seed n μ) (hc ω) T
  exact ⟨Y,L,⟨⟨adapted_flow _ a hc,fun ω i => evolve_cont _ (hc ω) i,
    a,hc,fun ω i => hz i ω,ae_of_all _ fun ω => e ω 1,hm⟩,e⟩⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.all_driven
#print axioms Unified.Theory12.DC30.all_driven
