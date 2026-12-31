import Unified.Laplace30.StampClip
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}
    {J : ℝ → Ω → Prop}

variable {t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

theorem read_value (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P)) :
    ∀ᵐ ω ∂P, truncatedValue D S hK p i ω =
      D.predictableIntegral (stamped_pred K p) (stamped_L2 a hK p i) ω -
        high a K * average S.area (unmarked f) ω := by
  have hf := strip_L2 (strip_le S) i
  filter_upwards [Lp.coeFn_sub
    (D.predictableIntegral (stamped_pred K p) (stamped_L2 a hK p i))
    (high a K • driftLp hf),Lp.coeFn_smul (high a K) (driftLp hf),
    (average_L2 hf).coeFn_toLp] with ω he hs hd
  change driftLp hf ω = average S.area (unmarked f) ω at hd
  unfold truncatedValue
  rw [he,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,hd]

omit m in
theorem average_clip (S : Strip) (hf : pastOnly t f) {ω : Ω} (h : (t : WithTop ℝ≥0) ≤ τ ω) :
    average S.area (unmarked (stopField τ f)) ω = average S.area (unmarked f) ω := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold unmarked stopField
  dsimp only
  split_ifs with he
  · rfl
  · exact (hf _ _ _ (fun hz => he ⟨hz.1,(WithTop.coe_le_coe.mpr hz.2).trans h⟩)).symm

theorem read_clip {R : Ω → ℝ} (r : Read D S hK R f) (hf : pastOnly t f)
    (hτ : IsStoppingTime F τ) :
    ∃ V, Read D S hK V (stopField τ f) ∧ ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → V ω = R ω := by
  obtain ⟨p,i,e⟩ := r
  let q := p.stopField hτ
  let j := plain_clip p i hτ
  refine ⟨_,⟨q,j,EventuallyEq.rfl⟩,?_⟩
  filter_upwards [stamped_clip D hK p i hf hτ,read_value D S hK p i,read_value D S hK q j,
    e] with ω hw hu hv he
  intro h
  exact hv.trans ((congrArg₂ (· - ·) (hw h)
    (congrArg (high a K * ·) (average_clip S hf h))).trans (he.trans hu).symm)

end Unified.Laplace30.MarkedGrid
