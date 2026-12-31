import Unified.Theory12.BandStop

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {H K B : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {a b : ℝ≥0} {X Y Z : ℝ≥0 → Ω → ℝ}

theorem read_inc (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (planeNoise P)) (hab : a ≤ b) :
    Reads W (fun ω => integralUpTo W h hf b ω - integralUpTo W h hf a ω)
      (zeroExtendField (timeWindow a b H)) := by
  refine reads_congr (reads_predictable (h.timeWindow a b)
    (timeWindow_memLp hf a b)) ?_ EventuallyEq.rfl
  rw [← integralUpTo_sub W h hf hab]
  exact (Lp.coeFn_sub _ _).symm

theorem read_inc_diff (W : WhiteNoise P F) (p : PredictableField F H)
    (q : PredictableField F K) (r : PredictableField F B)
    (hf : MemLp (zeroExtendField H) 2 (planeNoise P))
    (kf : MemLp (zeroExtendField K) 2 (planeNoise P))
    (bf : MemLp (zeroExtendField B) 2 (planeNoise P)) (hab : a ≤ b) (c : ℝ)
    (he : ∀ t ∈ Ioc a b, ∀ ω y, B t ω y = c * (H t ω y - K t ω y)) :
    ∀ᵐ ω ∂P, integralUpTo W r bf b ω - integralUpTo W r bf a ω =
      c * ((integralUpTo W p hf b ω - integralUpTo W p hf a ω) -
        (integralUpTo W q kf b ω - integralUpTo W q kf a ω)) := by
  refine reads_unique (read_inc W r bf hab) (reads_congr
    (reads_scale c (reads_sub (read_inc W p hf hab) (read_inc W q kf hab)))
    EventuallyEq.rfl (ae_of_all _ fun z => ?_))
  by_cases hz : z.1.toNNReal ∈ Ioc a b
  · simp only [zeroExtendField,timeWindow,ite_eq_left hz,he _ hz]
    split <;> simp
  · simp only [zeroExtendField,timeWindow,ite_eq_right hz]
    split <;> simp

variable [F.IsRightContinuous] [F.IsComplete P]

theorem agrees_early (rule : GridStopRule W) (h : PredictableField F H)
    (hl : LocallySquareIntegrable P H) (hx : IsLocalIntegral W h X)
    (ht : IsStoppingTime F τ) (hi : MemLp (zeroExtendField (stopField τ H)) 2 (planeNoise P))
    (s : ℝ≥0) :
    ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) ≤ τ ω → X s ω = integralUpTo W (h.stopField ht) hi s ω := by
  obtain ⟨U,_,_,hu,he⟩ := rule h hl ht hi
  filter_upwards [localIntegral_unique W h hl hx (localIntegral_spec W h hl).1,he s,hu s]
    with ω hw ha hb
  exact fun hh => (hw s).trans ((ha hh).trans hb)

omit [F.IsComplete P] in
theorem early_mem (h : PredictableField F H) {k : ℕ} (ht : IsStoppingTime F τ)
    (ha : ∀ ω, τ ω ≤ energyStop H k ω) :
    MemLp (zeroExtendField (stopField τ H)) 2 (planeNoise P) := by
  rw [← stopField_stopField (σ := τ) (τ := energyStop H k) ha]
  exact stopField_memLp ht (h.memLp_energyStop k)

end Unified.Theory12
