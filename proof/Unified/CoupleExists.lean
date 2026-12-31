import Unified.CoupleProduct
import Unified.CoupleProjection

/-! The completion of the relative self-product has two filtered
coordinates with the prescribed joint event probabilities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

universe v

theorem joining_exists {S : Type v} {L : MeasurableSpace S} [s : MeasurableSpace S]
    {R : Measure S} [IsProbabilityMeasure R] (hl : L ≤ s) (hc : Core R) :
    ∃ (T : Type v) (_ : MeasurableSpace T) (M : Measure T),
    IsProbabilityMeasure M ∧ M.IsComplete ∧ ∃ f g : T → S, Joining R L M f g := by
  obtain ⟨D,hD,hd⟩ := product_exists hl hc
  let T := NullMeasurableSpace (S × S) D
  let M : Measure T := D.completion
  have hM : IsProbabilityMeasure M := ⟨measure_univ (μ:=D)⟩
  let f : T → S := fun z => z.1
  let g : T → S := fun z => z.2
  have hf : Measurable f := (measurable_fst.nullMeasurable (μ:=D)).measurable'
  have hg : Measurable g := (measurable_snd.nullMeasurable (μ:=D)).measurable'
  have hr (A B : Set S) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      M.real (f ⁻¹' A ∩ g ⁻¹' B) = ∫ ω in A, R[oneOn B | L] ω ∂R := hd A B ha hb
  refine ⟨T,inferInstance,M,hM,inferInstance,f,g,hl,⟨hf,?_⟩,⟨hg,?_⟩,hr⟩
  · ext A ha
    rw [Measure.map_apply hf ha]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have he := hr A univ ha .univ
    simpa [oneOn,condExp_const hl,measureReal_def] using he
  · ext B hb
    rw [Measure.map_apply hg hb]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have he := hr univ B .univ hb
    rw [setIntegral_univ,integral_condExp hl] at he
    simpa [measureReal_def] using he.trans ((setIntegral_univ (μ:=R) (f:=oneOn B)).symm.trans
      (set_oneOn hb univ))

end Unified.Couple
