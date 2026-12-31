import GridBanach
import LinearOrder
import GaussianLinear

/-! Finite positive lattice feedback over an arbitrary deterministic horizon. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem TopologicalSpace
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ}
    {X J : ℝ≥0 → Ω → sites n → ℝ} {B c : ℝ × Ω × ℝ → ℝ} {L : ℝ}

variable {T : ℝ}

def triAction (T : ℝ) (c : ℝ × Ω × ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) := liftPlane c s ω y * window T H s ω y

theorem triAction_pred (T : ℝ) (p : PredictableField F (liftPlane c)) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (q : PredictableField F H) : PredictableField F (triAction T c H) :=
  Measurable.mul p (window_pred T q)

omit m in
theorem triAction_eq (T : ℝ) (c : ℝ × Ω × ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (triAction T c H) = c * frame T H := by
  ext z
  by_cases h : 0 ≤ z.1
  · simp [zeroExtendField,frame,h,triAction,liftPlane,Real.coe_toNNReal _ h]
  · simp [zeroExtendField,frame,h]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem Driven.triCouple (d : Driven W μ B X J) (hn : 0 < n) (i : sites n)
    (p : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L)
    (h : MemLp B 2 (planeNoise P)) (he : B =ᵐ[planeNoise P] c * frame T (cellField X)) :
    CoupledSite W (fun s ω => 0 - X s ω i) 0 (fun s ω => J s ω i) := by
  have ph := triAction_pred T p (d.predict hn)
  rw [← triAction_eq] at he
  have j := d.integral i ph h he
  have hu : MemLp (zeroExtendField (restrictSite i (triAction T c (cellField X)))) 2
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
        abs_neg,triAction,window,cellField,stair_inside (i := i) ((tile_iff hn _ _).mp hy)]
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

theorem AllDriven.triNonneg (d : AllDriven W μ B X J) (hn : 0 < n)
    (p : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L)
    (h : MemLp B 2 (planeNoise P)) (he : B =ᵐ[planeNoise P] c * frame T (cellField X)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, ∀ i, 0 ≤ X t ω i := by
  have hz : HeatPath (1/n) T.toNNReal (0 : sites n → ℝ) 0 0 0 := by
    intro t _ i
    have h₀ (k : ℤ) : zeroOutside (sites n) 0 k = 0 := by
      unfold zeroOutside
      split <;> rfl
    simp [heatDrift,h₀]
  have hh := band_order (base_rule W) (square_rule P F) (l := 1/(n:ℝ)) (T := T.toNNReal)
    (by positivity) (fun i => d.toDriven.triCouple hn i p bc hl h he)
    ((ae_of_all P fun ω => d.full ω T.toNNReal).mono fun ω hw => heat_step (by positivity) (fun _ => continuous_const)
      (d.cont ω) hz hw (fun _ _ _ _ => le_rfl))
    ((ae_of_all P fun ω => d.full ω T.toNNReal).mono fun ω hw i => by
      have ht : X 0 ω i = seed n μ i := by simpa [d.toDriven.zero] using hw 0 bot_le i
      exact sub_nonpos.mpr (ht.symm ▸ (show 0 ≤ seed n μ i by unfold seed; positivity)))
  exact hh.mono fun ω hw t ht i => sub_nonpos.mp (hw t ht i)

theorem tri_feedback (T : ℝ) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (mc : Measurable c) (pc : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) :
    Feedback P F T (L^2) (triAction T c) := by
  refine ⟨fun p => triAction_pred T pc p,fun p i => ?_,fun H => ?_,fun H V z => ?_⟩
  · rw [triAction_eq]
    exact act_mem mc bc p i
  · rw [triAction_eq]
    exact act_confined T c H
  · rw [triAction_eq,triAction_eq,Pi.mul_apply,Pi.mul_apply,← mul_sub,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((bc z).trans (le_abs_self L))) (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem tri_emitted_pos {n : ℕ} {X : ℝ≥0 → Ω → sites n → ℝ}
    (hx : ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, ∀ i, 0 ≤ X t ω i) :
    ∀ᵐ z ∂planeNoise P, 0 ≤ frame T (cellField X) z := by
  have h₁ : ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      ∀ t ≤ T.toNNReal, ∀ i, 0 ≤ X t p.1 i :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hx
  have h₂ : ∀ᵐ z ∂planeNoise P, ∀ t ≤ T.toNNReal, ∀ i, 0 ≤ X t z.2.1 i :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae h₁
  filter_upwards [h₂] with z hw
  rw [frame_value]
  split
  next hz =>
    have ht : z.1.toNNReal ≤ T.toNNReal := Real.toNNReal_mono hz.2.le
    unfold cellField
    by_cases h : cell n z.2.2 ∈ sites n
    · let i : sites n := ⟨cell n z.2.2,h⟩
      rw [stair_inside (i:=i) (x:=z.2.2) rfl]
      exact hw _ ht i
    · simp only [stair_outside h,le_refl]
  next => exact le_rfl



theorem tri_grid (ht : 0 < T) (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) (mc : Measurable c) (pc : PredictableField F (liftPlane c))
    (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L) :
    ∃ Y : ℝ × Ω × ℝ → ℝ, Measurable Y ∧ confined T Y ∧
      MemLp (c * Y) 2 (planeNoise P) ∧ GridReads W μ T n c Y ∧
      (∀ᵐ z ∂planeNoise P, 0 ≤ Y z) := by
  have fb := tri_feedback T P F mc pc bc
  obtain ⟨X,J,d,ix⟩ := solve_grid W μ hn ht fb
  rw [triAction_eq] at d
  have q := d.toDriven.predict hn
  have mx : Measurable (frame T (cellField X)) := (window_pred T q).measurable_zeroExtend
  have ib := act_mem mc bc q ix
  have nn := d.triNonneg (T := T) hn pc bc hl ib EventuallyEq.rfl
  refine ⟨frame T (cellField X),mx,frame_confined T _,ib,?_,tri_emitted_pos nn⟩
  exact ae_of_all _ fun p hp =>
    d.grid hn (mc.mul mx) (act_confined T c (cellField X)) hp

theorem tri_positive {f : ℝ≥0 → Ω → ℝ → ℝ} [IsFiniteMeasure μ]
    (ht : 0 < T) (mc : Measurable c) (pc : PredictableField F (liftPlane c))
    (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L) (p : PredictableField F f)
    (iy : MemLp (c * frame T f) 2 (planeNoise P)) (reads : LineReads W μ T c (frame T f)) :
    ∀ᵐ z ∂planeNoise P, 0 ≤ frame T f z := by
  choose Y my cy iy' eq sy using
    fun n : ℕ => tri_grid ht W μ (Nat.succ_pos (n+1)) mc pc bc hl
  have mf := (window_pred T p).measurable_zeroExtend
  obtain ⟨i,l⟩ := linear_grid_limit ht mc bc mf (frame_confined _ _) iy my cy iy' reads eq
  exact positive_energy_limit mf i sy l

end Unified.Theory12.DC30
end
#check @Unified.Theory12.DC30.triAction_pred
#print axioms Unified.Theory12.DC30.triAction_pred
#check @Unified.Theory12.DC30.triAction_eq
#print axioms Unified.Theory12.DC30.triAction_eq
#check @Unified.Theory12.DC30.Driven.triCouple
#print axioms Unified.Theory12.DC30.Driven.triCouple
#check @Unified.Theory12.DC30.AllDriven.triNonneg
#print axioms Unified.Theory12.DC30.AllDriven.triNonneg
#check @Unified.Theory12.DC30.tri_feedback
#print axioms Unified.Theory12.DC30.tri_feedback
#check @Unified.Theory12.DC30.tri_emitted_pos
#print axioms Unified.Theory12.DC30.tri_emitted_pos
#check @Unified.Theory12.DC30.tri_grid
#print axioms Unified.Theory12.DC30.tri_grid
#check @Unified.Theory12.DC30.tri_positive
#print axioms Unified.Theory12.DC30.tri_positive
