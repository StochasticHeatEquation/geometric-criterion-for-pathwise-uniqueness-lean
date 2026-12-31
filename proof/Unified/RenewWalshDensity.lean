import Unified.RenewWalshTranslate

/- The positive-box argument adapts SheTheorem.PredictableIntegral,
NativePredictableBox and IndicatorClosure to arbitrary closed subspaces.
Source: mdramdani898-lab/she-pathwise-uniqueness-lean,
ae4f831b2135af23f32fa37b850ce843a59cafef (Apache 2.0, LICENSE-SheTheorem). -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

namespace Transport

/-- A predictable field belongs to any closed linear subspace containing
the predictable rectangle indicators. The positive boxes exclude the null
initial time slice. -/
theorem of_blocks {U : Submodule ℝ (FieldL2 P)} (hc : IsClosed (U : Set (FieldL2 P)))
    (hb : ∀ B ∈ predictableBlocks F, HasIndicator U B)
    (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (μ P)) :
    hf.toLp _ ∈ U := by
  apply hc.mem_of_tendsto (fieldBox_toLp_tendsto hf)
  refine Eventually.of_forall fun n => ?_
  have eq : (hf.indicator (measurableSet_fieldBox n).nullMeasurableSet).toLp _ =
      (hf.indicator (measurableSet_positiveBox n).nullMeasurableSet).toLp _ := by
    apply MemLp.toLp_congr
    have hn : ∀ᵐ p ∂μ P, p ∉ ({(0 : ℝ)} ×ˢ (univ : Set (Ω × ℝ))) := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using fieldMeasure_timeSlice P 0
    filter_upwards [hn] with p hp
    have hne : p.1 ≠ 0 := by simpa using hp
    rcases lt_or_gt_of_ne hne with ht | ht
    · simp [Set.indicator, zeroExtendField, ht.not_ge]
    · have he : p ∈ fieldBox Ω n ↔ p ∈ positiveBox Ω n := by
        simp [fieldBox, positiveBox, ht, abs_le, (le_trans (neg_nonpos.mpr (Nat.cast_nonneg n)) ht.le)]
      by_cases hh : p ∈ fieldBox Ω n
      · simp [hh, he.mp hh]
      · simp [hh, he.not.mp hh]
  rw [eq]
  apply boxedField_mem_of_indicators hc (measurableSet_positiveBox n) h.measurable_zeroExtend hf
  intro S hs
  obtain ⟨B,hB,he⟩ := measurable_nativeCoordinates_box F n
    (show MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ | H p.1.1 p.1.2 p.2 ∈ S} from h hs)
  have heq : positiveBox Ω n ∩ zeroExtendField H ⁻¹' S = positiveBox Ω n ∩ B := by
    ext p
    apply and_congr_right
    intro hp
    have hh := Set.ext_iff.mp he (⟨p,hp⟩ : positiveBox Ω n)
    simpa [zeroExtendField, nativeCoordinates, hp.1.1.le] using hh.symm
  rw [heq]
  have hp := positiveBox_mem_blocks F n
  refine hasIndicator_inter_of_generateFrom hc (predictableBlocks_isPiSystem F) (hb _ hp) ?_ hB
  intro C hC
  rcases (positiveBox Ω n ∩ C).eq_empty_or_nonempty with h0|h1
  · rw [h0]; exact HasIndicator.empty
  exact hb _ (predictableBlocks_isPiSystem F _ hp _ hC h1)

variable (W : WhiteNoise P F) (V : WhiteNoise P (filtration hτ))

abbrev dom (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :=
  (elementarySubspace P F).topologicalClosure

def agree : Submodule ℝ (FieldL2 P) where
  carrier := {x | ∃ (hx : x ∈ dom P (filtration hτ)) (hy : pull hτ P x ∈ dom P F),
    closureIntegral V ⟨x,hx⟩ = closureIntegral W ⟨pull hτ P x,hy⟩}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, by simp, ?_⟩
    exact (map_zero (closureIntegral V)).trans ((map_zero (closureIntegral W)).symm.trans
      (congrArg (closureIntegral W) (Subtype.ext (map_zero (pull hτ P)).symm)))
  add_mem' := by
    rintro x y ⟨hx,hy,he⟩ ⟨hx',hy',he'⟩
    refine ⟨Submodule.add_mem _ hx hx',by rw [map_add];exact Submodule.add_mem _ hy hy',?_⟩
    have eq := congrArg₂ (· + ·) he he'
    rw [← map_add,← map_add] at eq
    exact eq.trans (congrArg (closureIntegral W) (Subtype.ext (map_add _ _ _).symm))
  smul_mem' := by
    rintro c x ⟨hx,hy,he⟩
    refine ⟨Submodule.smul_mem _ c hx,by rw [map_smul];exact Submodule.smul_mem _ c hy,?_⟩
    have eq := congrArg (c • ·) he
    rw [← map_smul,← map_smul] at eq
    exact eq.trans (congrArg (closureIntegral W) (Subtype.ext (map_smul _ _ _).symm))

theorem agree_closed : IsClosed (agree hτ W V : Set (FieldL2 P)) := by
  apply IsSeqClosed.isClosed
  intro u x hu ht
  choose hs hf he using hu
  have hp := ((pull hτ P).continuous.tendsto x).comp ht
  have hx := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
    (Eventually.of_forall hs)
  have hy := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hp
    (Eventually.of_forall hf)
  refine ⟨hx,hy,?_⟩
  have h₁ := ((closureIntegral V).continuous.tendsto ⟨x,hx⟩).comp
    (tendsto_subtype_rng.mpr (show Tendsto (fun n => (⟨u n,hs n⟩ : dom P (filtration hτ)).val)
      atTop (𝓝 x) from ht))
  have h₂ := ((closureIntegral W).continuous.tendsto ⟨_,hy⟩).comp
    (tendsto_subtype_rng.mpr (show Tendsto (fun n => (⟨_,hf n⟩ : dom P F).val)
      atTop (𝓝 (pull hτ P x)) from hp))
  exact tendsto_nhds_unique (h₁.congr he) h₂

end Transport
end Unified.Shift
