import Unified.Local16.LogSample

/-! Extend localizing times past a deterministic terminal time by infinity.
No assumption on the driver after the terminal time is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {τ : Ω → ℝ≥0}

variable {Q : Measure Ω} {L : ℝ≥0 → Ω → ℝ}

theorem sample_meas (ha : Adapted F L)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (fun t => L t ω))
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    AEStronglyMeasurable (fun ω => L (τ ω) ω) Q := by
  obtain ⟨d,hd,hl,he⟩ := sample_grid hτ
  have hm (n) : Measurable (fun ω => L (d n ω) ω) :=
    grid_real (hd n) (he n) (Y := L) (fun t => (ha t).mono (F.le _) le_rfl)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable) ?_
  filter_upwards [hc] with ω h
  exact (continuousWithinAt_Ioi_iff_Ici.mp (h.isRightContinuous _)).tendsto.comp (hl ω)

def pastHorizon (T : ℝ≥0) (τ : Ω → ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if τ ω < T then ↑(τ ω) else ⊤

theorem past_stop (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) :
    IsStoppingTime F (pastHorizon T τ) := by
  intro t
  rcases lt_or_ge t T with h|h
  · have he : {ω | pastHorizon T τ ω ≤ t} = {ω | (τ ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      by_cases hw : τ ω < T
      · simp [pastHorizon,hw]
      · simp only [pastHorizon,hw,↓reduceIte,mem_ofPred_eq]
        exact iff_of_false (WithTop.not_top_le_coe t)
          (fun e => hw ((WithTop.coe_le_coe.mp e).trans_lt h))
    rw [he]
    exact hτ t
  · have he : {ω | pastHorizon T τ ω ≤ t} = {ω | (τ ω : WithTop ℝ≥0) < T} := by
      ext ω
      by_cases hw : τ ω < T
      · simp only [pastHorizon,hw,↓reduceIte,mem_ofPred_eq]
        exact iff_of_true (WithTop.coe_le_coe.mpr (hw.le.trans h)) (WithTop.coe_lt_coe.mpr hw)
      · simp only [pastHorizon,hw,↓reduceIte,mem_ofPred_eq]
        exact iff_of_false (WithTop.not_top_le_coe t) (fun e => hw (WithTop.coe_lt_coe.mp e))
    rw [he]
    exact F.mono h _ (hτ.measurableSet_lt T)

theorem horizon_local {σ : ℕ → Ω → ℝ≥0}
    (hs : ∀ n, IsStoppingTime F (fun ω => (σ n ω : WithTop ℝ≥0)))
    (hm : ∀ ω, Monotone (fun n => σ n ω))
    (he : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, T ≤ σ n ω)
    (h₀ : ∀ᵐ ω ∂Q, L 0 ω = 0)
    (hT : ∀ r ω, L r ω = L (min r T) ω)
    (hi : ∀ n t, MemLp (fun ω => L (min (σ n ω) t) ω) 2 Q) :
    Locally (fun Y => ∀ t, MemLp (Y t) 2 Q) F L Q := by
  let ρ := fun n => pastHorizon T (σ n)
  have hp : IsLocalizingSequence F ρ Q := by
    refine ⟨⟨fun n => past_stop (hs n) T,?_⟩,?_⟩
    · filter_upwards [he] with ω h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h] with n hn
      simp [ρ,pastHorizon,hn.not_gt]
    · refine ae_of_all _ (fun ω i j hij => ?_)
      have h := hm ω hij
      by_cases hj : σ j ω < T
      · simp only [ρ,pastHorizon,h.trans_lt hj,hj,↓reduceIte]
        exact WithTop.coe_le_coe.mpr h
      · simp [ρ,pastHorizon,hj]
  refine ⟨ρ,hp,fun n t => (hi n t).ae_eq ?_⟩
  filter_upwards [h₀] with ω hw
  by_cases h : σ n ω < T
  · have hr : ρ n ω = ↑(σ n ω) := by simp [ρ,pastHorizon,h]; rfl
    unfold stoppedProcess
    rw [hr,← WithTop.coe_min,min_comm t]
    change L _ ω = {ω | (⊥ : WithTop ℝ≥0) < ρ n ω}.indicator (L (min (σ n ω) t)) ω
    by_cases hz : σ n ω = 0
    · rw [indicator_of_notMem]
      · simp [hz,hw]
      · rw [mem_ofPred_eq,hr,hz]
        exact lt_irrefl _
    · exact (indicator_of_mem (show ω ∈ {ω | (⊥ : WithTop ℝ≥0) < ρ n ω} from by
        rw [mem_ofPred_eq,hr]
        exact WithTop.coe_lt_coe.mpr (pos_of_ne_zero hz)) _).symm
  · have ht := le_of_not_gt h
    have hmin : min (min (σ n ω) t) T = min t T := by
      rw [min_right_comm,min_eq_right ht,min_comm]
    have hr : ρ n ω = ⊤ := by simp [ρ,pastHorizon,h]
    rw [stoppedProcess_eq_of_le (show (t : WithTop ℝ≥0) ≤ ρ n ω by rw [hr]; exact le_top),
      indicator_of_mem, hT (min (σ n ω) t),hmin]
    · exact (hT t ω).symm
    · rw [mem_ofPred_eq,hr]
      exact bot_lt_top

end Unified.Local16
