import Unified.Laplace30.UntilRead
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

def pastOnly (t : ℝ≥0) (f : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ s ω y, ¬ (0 < s ∧ s ≤ t) → f s ω y = 0

omit [IsProbabilityMeasure P] in
theorem plain_clip (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hτ : IsStoppingTime F τ) :
    MemLp (plain (stopField τ f)) 2 (baseMeasure P) := by
  refine i.mono (basic_meas (p.stopField hτ)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  unfold plain stopField
  split_ifs <;> simp

theorem stamped_past (D : Stable.MarkedPRM a P F) (hK : 0 < K)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hf : pastOnly t f) :
    D.process (stamped_pred K p) (stamped_L2 a hK p i) t =ᵐ[P]
      ⇑(D.predictableIntegral (stamped_pred K p) (stamped_L2 a hK p i)) := by
  refine (D.process_ae _ _ t).trans ?_
  have he : Stable.stopped (fun _ => (t : WithTop ℝ≥0)) (stamped K f)
      =ᵐ[P.prod (Stable.intensity a)] stamped K f := by
    refine ae_of_all _ fun z => ?_
    unfold Stable.stopped
    by_cases h : 0 < z.2.1 ∧ z.2.1 ≤ t
    · exact indicator_of_mem (show z ∈ Stable.untilSet (fun _ => (t : WithTop ℝ≥0))
        from ⟨h.1,WithTop.coe_le_coe.mpr h.2⟩) _
    · rw [indicator_of_notMem (show z ∉ Stable.untilSet (fun _ => (t : WithTop ℝ≥0))
        from fun q => h ⟨q.1,WithTop.coe_le_coe.mp q.2⟩),stamped,hf _ _ _ h,zero_mul]
  rw [D.integral_congr ((stamped_pred K p).stopped (isStoppingTime_const F t))
    (Stable.stopped_memLp (isStoppingTime_const F t) (stamped_L2 a hK p i))
    (stamped_pred K p) (stamped_L2 a hK p i) he]

theorem stamped_clip (D : Stable.MarkedPRM a P F) (hK : 0 < K)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hf : pastOnly t f) (hτ : IsStoppingTime F τ) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      D.predictableIntegral (stamped_pred K (p.stopField hτ))
        (stamped_L2 a hK (p.stopField hτ) (plain_clip p i hτ)) ω =
      D.predictableIntegral (stamped_pred K p) (stamped_L2 a hK p i) ω := by
  have hg : pastOnly t (stopField τ f) := by
    intro s ω y h
    unfold stopField
    split_ifs
    · exact hf s ω y h
    · rfl
  have hc : Stable.stopped τ (stamped K (stopField τ f))
      =ᵐ[P.prod (Stable.intensity a)] Stable.stopped τ (stamped K f) := by
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ Stable.untilSet τ
    · rw [Stable.stopped,Stable.stopped,indicator_of_mem hz,indicator_of_mem hz,
        stamped,stamped,stopField]
      split_ifs with h
      · rfl
      · exact (h hz).elim
    · simp [Stable.stopped,indicator_of_notMem hz]
  filter_upwards [D.process_congr_until (stamped_pred K (p.stopField hτ))
    (stamped_L2 a hK (p.stopField hτ) (plain_clip p i hτ)) (stamped_pred K p)
    (stamped_L2 a hK p i) hτ hc t,stamped_past D hK p i hf,
    stamped_past D hK (p.stopField hτ) (plain_clip p i hτ) hg] with ω hw hx hy
  intro h
  exact hy.symm.trans ((hw h).trans hx)

end Unified.Laplace30.MarkedGrid
