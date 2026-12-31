import Unified.Theory05.GridTransfer
import Unified.Theory05.GridMartingale

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem fixed_horizon (hm : Martingale X F P) (T : ℝ≥0) : Martingale (cap X T) F P := by
  refine ⟨fun u => (hm.1 _).mono (F.mono (min_le_left ..)),?_⟩
  intro s t hst
  unfold cap
  rcases le_total s T with hs|hs
  · rw [min_eq_left hs]
    exact hm.condExp_ae_eq (le_min hst hs)
  · rw [min_eq_right hs,min_eq_right (hs.trans hst)]
    exact EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (F.le s) ((hm.1 T).mono (F.mono hs)) (hm.integrable T))

omit m in
theorem cap_stop (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    cap (stoppedProcess X τ) T = stoppedProcess (cap X T) τ := by
  funext u ω
  change X (timeCap (τ ω) (min u T)) ω = X (min (timeCap (τ ω) u) T) ω
  have he : timeCap (τ ω) (min u T) = min (timeCap (τ ω) u) T := by
    apply WithTop.coe_injective
    rw [cap_coe,WithTop.coe_min,WithTop.coe_min,cap_coe]
    exact min_right_comm ..
  rw [he]

/-- The localizing sequence depends only on the original pair, hence not
on the test, the size of the family, or the finite horizon. -/
theorem simultaneous_correct (xz : X 0 = 0) (qz : q 0 = 0)
    (xa : Adapted F X) (qa : Adapted F q)
    (xc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (qc : ∀ᵐ ω ∂P, Monotone (fun t => q t ω) ∧ Continuous (fun t => q t ω))
    (xm : Locally (fun Z => Martingale Z F P) F X P)
    (sm : Locally (fun Z => Martingale Z F P) F (fun t ω => X t ω ^ 2 - q t ω) P) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F ρ P ∧
      ∀ n (f : RealTest), Martingale (stoppedProcess (f.correct X q) (ρ n)) F P := by
  obtain ⟨ρ,hρ,h⟩ := localize xz qz xa qa xc qc xm sm
  refine ⟨ρ,hρ,fun n f => replace_mg (formula (h n) f) (fun u => ?_)⟩
  filter_upwards [xc,qc] with ω hx hq using stopped_correct f hq.1 hq.2 hx (ρ n) u

theorem real_ito : RealIto F P := by
  intro X q xz qz xa qa xc qc xm sm T k f
  obtain ⟨ρ,hρ,h⟩ := simultaneous_correct xz qz xa qa xc qc xm sm
  refine ⟨ρ,hρ,fun n i => ?_⟩
  rw [← cap_stop]
  exact fixed_horizon (h n (f i)) T

#print axioms real_ito
end Theory05.Walsh.Grid
