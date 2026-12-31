import Unified.Theory15.UnitConvolution14

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
namespace Unified.Theory15
open AfterCut UnitNoise14
open Local16.ClockRoot (Driver)
open SHEClosed.Weighted (unitBox)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}

/-- The constants are functions of the index. The event quantifier is
inside the choice of one integral on the original filtered space. -/
theorem weighted_noise_kernel (d : Driver P F a) (hp : Tail.Pred F H)
    (hf : (∫⁻ ω, charge a H ω ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → V, Convolution d H M ∧
      ((∫⁻ ω, eLpNorm (output M ω) 2 unitBox ∂P) ≤
        firstC a * (∫⁻ ω, charge a H ω ∂P) ∧
       firstC a * (∫⁻ ω, charge a H ω ∂P) ≤
        (firstC a * compareC a) * (∫⁻ ω, two H ω ∂P)) ∧
      (∀ G : Set Ω, MeasurableSet[F 0] G → Bounds P G a H M) ∧
      ∀ G : Set Ω, MeasurableSet[F 0] G →
        ∃ N : ℝ≥0 → Ω → V, Convolution d (onEvent G H) N ∧
          ∀ᵐ ω ∂P, ∀ t, N t ω = G.indicator (M t) ω := by
  obtain ⟨M,j⟩ := construct d hp hf
  refine ⟨M,j,j.global_bounds,j.estimate,?_⟩
  intro G hG
  have f : (∫⁻ ω in G, charge a H ω ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hf (lintegral_mono' Measure.restrict_le_self le_rfl)
  obtain ⟨N,k,_⟩ := construct_event d hp hG f
  exact ⟨N,k,j.restrict hG k⟩

/-- Existence on a single initial event requires only the localized norm. -/
theorem weighted_noise_kernel_event (d : Driver P F a) (hp : Tail.Pred F H)
    (hG : MeasurableSet[F 0] G) (hf : (∫⁻ ω in G, charge a H ω ∂P) ≠ ∞) :
    ∃ N : ℝ≥0 → Ω → V, Convolution d (onEvent G H) N ∧
      (∫⁻ ω, eLpNorm (output N ω) 2 unitBox ∂P) ≤
        firstC a * (∫⁻ ω in G, charge a H ω ∂P) ∧
      firstC a * (∫⁻ ω in G, charge a H ω ∂P) ≤
        (firstC a * compareC a) * (∫⁻ ω in G, two H ω ∂P) :=
  construct_event d hp hG hf

theorem weighted_noise_kernel_white (W : WhiteNoise P F) (hp : Tail.Pred F H)
    (hf : (∫⁻ ω, charge 2 H ω ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → V, Convolution (.white W) H M ∧
      WhiteTests W H M ∧ ∀ G, MeasurableSet[F 0] G → Bounds P G 2 H M := by
  obtain ⟨M,j⟩ := construct (.white W) hp hf
  exact ⟨M,j,j.test,j.estimate⟩

theorem weighted_noise_kernel_marked {δ : Stable.Index} (D : Stable.MarkedPRM δ P F)
    (hp : Tail.Pred F H) (hf : (∫⁻ ω, charge δ.val H ω ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → V, Convolution (.marked D) H M ∧
      MarkedTests D H M ∧ ∀ G, MeasurableSet[F 0] G → Bounds P G δ.val H M := by
  obtain ⟨M,j⟩ := construct (.marked D) hp hf
  exact ⟨M,j,j.test,j.estimate⟩

theorem weighted_noise_kernel_of_two (d : Driver P F a) (hp : Tail.Pred F H)
    (hf : (∫⁻ ω, two H ω ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → V, Convolution d H M ∧
      ∀ G, MeasurableSet[F 0] G →
        (∫⁻ ω in G, eLpNorm (output M ω) 2 unitBox ∂P) ≤
          (firstC a * compareC a) * (∫⁻ ω in G, two H ω ∂P) := by
  obtain ⟨ha,ha'⟩ := range_index d
  have h := charge_le_two (P:=P) (H:=H) ha ha' univ
  rw [Measure.restrict_univ] at h
  have hc := ENNReal.mul_ne_top (compareC_spec ha ha').1 hf
  obtain ⟨M,j⟩ := construct d hp (ne_top_of_le_ne_top hc h)
  exact ⟨M,j,fun G hG => (j.estimate G hG).1.trans (j.estimate G hG).2⟩

end Unified.Theory15
