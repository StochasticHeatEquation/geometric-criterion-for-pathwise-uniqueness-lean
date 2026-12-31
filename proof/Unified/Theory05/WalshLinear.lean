import SheTheorem.LocalIntegral
import Unified.Theory05.LevyWhite

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

abbrev Field (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ
abbrev Global (P : Measure Ω) (K : Field Ω) :=
  MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume))

def mix (H : Fin d → Field Ω) (c : Fin d → ℝ) : Field Ω :=
  fun t ω x => ∑ i, c i * H i t ω x

variable {H : Fin d → Field Ω}

theorem pred_mix (hp : ∀ i, PredictableField F (H i)) (c : Fin d → ℝ) :
    PredictableField F (mix H c) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hp i)

omit m in
theorem stop_mix (H : Fin d → Field Ω) (c : Fin d → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stopField τ (mix H c) = mix (fun i => stopField τ (H i)) c := by
  funext t ω x
  simp only [stopField,mix]
  split <;> simp_all

theorem global_mix (hf : ∀ i, Global P (H i)) (c : Fin d → ℝ) :
    Global P (mix H c) := by
  have he : zeroExtendField (mix H c) = fun p => ∑ i, c i * zeroExtendField (H i) p := by
    funext p
    simp only [zeroExtendField,mix]
    split <;> simp_all
  unfold Global
  rw [he]
  exact memLp_finsetSum _ fun i _ => (hf i).const_mul (c i)

theorem lp_mix {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : Fin d → ℝ) (f : Fin d → Lp ℝ 2 μ) :
    ⇑(∑ i, c i • f i) =ᵐ[μ] fun p => ∑ i, c i * f i p := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • f i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (f i))] with p h g
  rw [h]
  exact Finset.sum_congr rfl fun i _ => g i

variable [IsProbabilityMeasure P] (W : WhiteNoise P F)

/-- Linearity at the level of the isometric closure, before choosing versions. -/
theorem integral_mix (hp : ∀ i, PredictableField F (H i))
    (hf : ∀ i, Global P (H i)) (c : Fin d → ℝ) (t : ℝ≥0) :
    integralUpTo W (pred_mix hp c) (global_mix hf c) t =
      ∑ i, c i • integralUpTo W (hp i) (hf i) t := by
  unfold integralUpTo predictableIntegral
  simp only [← map_smul, ← map_sum]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  apply Lp.ext
  let g (i : Fin d) := timeWindow_memLp (hf i) 0 t
  refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_
    (lp_mix c (fun i => (g i).toLp _)).symm)
  filter_upwards [ae_all_iff.mpr fun i => (g i).coeFn_toLp] with p h
  simp only [h,zeroExtendField,mix,timeWindow]
  split_ifs <;> simp_all

variable [F.IsRightContinuous]

/-- One sequence for the whole family, chosen before the coefficients. -/
theorem common (hp : ∀ i, PredictableField F (H i))
    (hl : ∀ i, LocallySquareIntegrable P (H i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
      ∀ n i, Global P (stopField (τ n) (H i)) := by
  suffices aux : ∀ S : Finset (Fin d), ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence F τ P ∧ ∀ i ∈ S, τ ≤ energyStop (H i) by
    obtain ⟨τ,hτ,he⟩ := aux Finset.univ
    refine ⟨τ,hτ,fun n i => ?_⟩
    have h := stopField_memLp (hτ.isStoppingTime n) ((hp i).memLp_energyStop (P := P) n)
    rwa [stopField_stopField (he i (Finset.mem_univ _) n)] at h
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,isLocalizingSequence_const_top F P,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨τ,hτ,he⟩ := ih
    refine ⟨_,hτ.min ((hl i).isLocalizingSequence (hp i)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact fun n ω => min_le_right _ _
    · exact fun n ω => (min_le_left _ _).trans (he j h n ω)

end Theory05.Walsh
