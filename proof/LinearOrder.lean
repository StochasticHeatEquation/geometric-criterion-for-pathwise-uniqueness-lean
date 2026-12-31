import FiniteWhite

/-! The nonnegative cone for a random bounded multiplier, not necessarily
constant in a tile. The grid has no sign or ordering input. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem TopologicalSpace
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B c : ℝ × Ω × ℝ → ℝ} {L : ℝ}

def liftPlane (c : ℝ × Ω × ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) := c (s,ω,y)

def restrictSite (j : sites n) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  (tile n j.val).indicator (fun _ => H s ω y / (1/(n:ℝ))) y

theorem restrict_pred {H : ℝ≥0 → Ω → ℝ → ℝ} (p : PredictableField F H) (j : sites n) :
    PredictableField F (restrictSite j H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField restrictSite Set.indicator
  exact Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from measurableSet_Ico))
    (Measurable.div_const p _) measurable_const

omit m in
theorem restrict_eq (j : sites n) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (restrictSite j H) = tileIn j (zeroExtendField H) := by
  ext z
  simp only [zeroExtendField,restrictSite,tileIn,Set.indicator]
  split_ifs <;> simp

def action (c : ℝ × Ω × ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) := liftPlane c s ω y * window 1 H s ω y

theorem action_pred (p : PredictableField F (liftPlane c)) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (q : PredictableField F H) : PredictableField F (action c H) :=
  Measurable.mul p (window_pred 1 q)

omit m in
theorem action_eq (c : ℝ × Ω × ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (action c H) = c * frame 1 H := by
  ext z
  by_cases h : 0 ≤ z.1
  · simp [zeroExtendField,frame,h,action,liftPlane,Real.coe_toNNReal _ h]
  · simp [zeroExtendField,frame,h]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem Driven.integral (d : Driven W μ B X J) (i : sites n)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (ph : PredictableField F H) (h : MemLp B 2 (planeNoise P))
    (he : B =ᵐ[planeNoise P] zeroExtendField H) :
    IsLocalIntegral W (restrict_pred ph i) (fun s ω => J s ω i) := by
  have hu : tileIn i B =ᵐ[planeNoise P] zeroExtendField (restrictSite i H) := by
    rw [restrict_eq]
    filter_upwards [he] with z hz
    simp only [tileIn,hz]
  have hi := (tile_mem i h).ae_eq hu
  have he' (t : ℝ≥0) : (fun ω => J t ω i) =ᵐ[P] integralUpTo W (restrict_pred ph i) hi t := by
    have hW := window_read (W := W) (restrict_pred ph i) hi hu (t:ℝ)
      (Y := integralUpTo W (restrict_pred ph i) hi (t:ℝ).toNNReal) EventuallyEq.rfl
    simpa only [Real.toNNReal_coe] using reads_unique (d.noise i t) hW
  exact ⟨fun ω => d.cc ω i,fun k t => (integralUpTo_stopped_ae W (restrict_pred ph i) hi
    ((restrict_pred ph i).isStoppingTime_energyStop k) he' (fun ω => d.cc ω i) t).symm⟩

theorem Driven.couple (d : Driven W μ B X J) (hn : 0 < n) (i : sites n)
    (p : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L)
    (h : MemLp B 2 (planeNoise P)) (he : B =ᵐ[planeNoise P] c * emitted X) :
    CoupledSite W (fun s ω => 0 - X s ω i) 0 (fun s ω => J s ω i) := by
  have ph := action_pred p (d.predict hn)
  rw [emitted,← action_eq] at he
  have j := d.integral i ph h he
  have hu : MemLp (zeroExtendField (restrictSite i (action c (cellField X)))) 2
      (planeNoise P) := by
    rw [restrict_eq]
    exact tile_mem i (h.ae_eq he)
  have h₀ : SiteNoise W (tile n i.val) 1 1 (fun _ => 0) 0 0 :=
    zero_site W _ _ _ rfl
  obtain ⟨q,j₀⟩ := h₀
  have hz : MemLp (zeroExtendField (signal (tile n i.val) 1 1 (fun _ => 0)
      (0 : ℝ≥0 → Ω → ℝ))) 2 (planeNoise P) := by
    refine (MemLp.zero (p := 2) (μ := planeNoise P) (ε := ℝ)).ae_eq ?_
    exact ae_of_all _ fun z => by simp [signal,zeroExtendField,Set.indicator,ite_self]
  refine ⟨fun t => measurable_const.sub (d.ad i t),fun ω => continuous_const.sub (d.cont ω i),
    _,_,q,restrict_pred ph i,mem_local_field q hz,mem_local_field (restrict_pred ph i) hu,
    j₀,j,L / (1/(n:ℝ)),tile n i.val,by positivity,measurableSet_Ico,by simp [tile],?_,?_⟩
  · intro s ω y
    by_cases hy : y ∈ tile n i.val
    · simp only [signal,restrictSite,indicator_of_mem hy,mul_zero,div_one,zero_sub,
        abs_neg,action,window,cellField,stair_inside (i := i) ((tile_iff hn _ _).mp hy)]
      rw [abs_div,abs_of_pos (show 0 < 1/(n:ℝ) by positivity),div_mul_eq_mul_div,abs_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split
      · exact mul_le_mul_of_nonneg_right (bc _) (abs_nonneg _)
      · simp only [abs_zero,mul_zero]
        exact mul_nonneg hl (abs_nonneg _)
    · simp only [signal,restrictSite,indicator_of_notMem hy,sub_zero,abs_zero]
      positivity
  · intro s ω y hy
    simp [signal,restrictSite,hy]

theorem Driven.nonneg (d : Driven W μ B X J) (hn : 0 < n)
    (p : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L)
    (h : MemLp B 2 (planeNoise P)) (he : B =ᵐ[planeNoise P] c * emitted X) :
    ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), ∀ i, 0 ≤ X t ω i := by
  have hz : HeatPath (1/n) 1 (0 : sites n → ℝ) 0 0 0 := by
    intro t _ i
    have h₀ (k : ℤ) : zeroOutside (sites n) 0 k = 0 := by
      unfold zeroOutside
      split <;> rfl
    simp [heatDrift,h₀]
  have hh := band_order (base_rule W) (square_rule P F) (l := 1/(n:ℝ)) (T := 1)
    (by positivity) (fun i => d.couple hn i p bc hl h he)
    (d.eqn.mono fun ω hw => heat_step (by positivity) (fun _ => continuous_const)
      (d.cont ω) hz hw (fun _ _ _ _ => le_rfl))
    (d.eqn.mono fun ω hw i => by
      have ht : X 0 ω i = seed n μ i := by simpa [d.zero] using hw 0 zero_le_one i
      exact sub_nonpos.mpr (ht.symm ▸ (show 0 ≤ seed n μ i by unfold seed; positivity)))
  exact hh.mono fun ω hw t ht i => sub_nonpos.mp (hw t ht i)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.Driven.nonneg
#print axioms Unified.Theory12.DC30.Driven.nonneg
