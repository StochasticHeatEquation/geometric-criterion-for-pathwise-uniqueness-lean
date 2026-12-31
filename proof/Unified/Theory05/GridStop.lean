import Unified.Theory05.GridExit

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

structure Bounded (X q : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) (C : ℝ) : Prop where
  hx : Martingale X F P
  hs : Martingale (fun t ω => X t ω ^ 2 - q t ω) F P
  x0 : X 0 = 0
  q0 : q 0 = 0
  pos : 0 ≤ C
  paths : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ Continuous (fun t => q t ω) ∧
    Monotone (fun t => q t ω) ∧ ∀ t, |X t ω| ≤ C ∧ |q t ω| ≤ C

omit m in
theorem zero_stop (hz : X 0 = 0) (τ : Ω → WithTop ℝ≥0) : stoppedProcess X τ 0 = 0 := by
  funext ω
  rw [stoppedProcess_eq_of_le (show ((0:ℝ≥0):WithTop ℝ≥0) ≤ τ ω from bot_le),hz]

theorem expose (hz : X 0 = 0) (hl : Locally (fun Y => Martingale Y F P) F X P) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F ρ P ∧
      ∀ n, Martingale (stoppedProcess X (ρ n)) F P := by
  obtain ⟨ρ,hr,hm⟩ := hl
  refine ⟨ρ,hr,fun n => ?_⟩
  have he : stoppedProcess (fun i => {ω | ⊥ < ρ n ω}.indicator (X i)) (ρ n) =
      stoppedProcess X (ρ n) := by
    funext t ω
    rw [stoppedProcess_indicator_comm]
    by_cases h : ⊥ < ρ n ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      unfold stoppedProcess
      rw [le_bot_iff.mp (le_of_not_gt h),min_eq_right bot_le]
      exact (congrFun hz ω).symm
  rw [← he]
  exact hm n

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem shorter (hc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω))
    (hm : Martingale (stoppedProcess X σ) F P) (ht : IsStoppingTime F τ) (hle : τ ≤ σ) :
    Martingale (stoppedProcess X τ) F P := by
  rw [← stoppedProcess_stoppedProcess_of_le_right hle]
  exact sample hm (hc.mono fun _ h => path_stop h σ) ht

theorem localize [F.IsRightContinuous] (xz : X 0 = 0) (qz : q 0 = 0)
    (xa : Adapted F X) (qa : Adapted F q)
    (xc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (qc : ∀ᵐ ω ∂P, Monotone (fun t => q t ω) ∧ Continuous (fun t => q t ω))
    (xm : Locally (fun Z => Martingale Z F P) F X P)
    (sm : Locally (fun Z => Martingale Z F P) F (fun t ω => X t ω ^ 2 - q t ω) P) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F ρ P ∧
      ∀ n, Bounded (stoppedProcess X (ρ n)) (stoppedProcess q (ρ n)) F P n := by
  obtain ⟨σ,hσ,hx⟩ := expose xz xm
  obtain ⟨π,hπ,hs⟩ := expose (by funext ω; simp [xz,qz]) sm
  have hh := (hσ.min hπ).min ((exit_seq xa xc).min (exit_seq qa (qc.mono fun _ h => h.2)))
  refine ⟨_,hh,fun n => ⟨shorter xc (hx n) (hh.isStoppingTime n) ?_,
    shorter ?_ (hs n) (hh.isStoppingTime n) ?_,zero_stop xz _,zero_stop qz _,by positivity,?_⟩⟩
  · exact fun _ => (min_le_left ..).trans (min_le_left ..)
  · filter_upwards [xc,qc] with ω h g using (h.pow 2).sub g.2
  · exact fun _ => (min_le_left ..).trans (min_le_right ..)
  · filter_upwards [xc,qc] with ω h g
    refine ⟨path_stop h _,path_stop g.2 _,?_,fun t => ⟨under_exit xz h ?_ t,
      under_exit qz g.2 ?_ t⟩⟩
    · intro s t hst
      apply g.1
      exact WithTop.untopA_mono ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
        (min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl)
    · exact fun _ => (min_le_right ..).trans (min_le_left ..)
    · exact fun _ => (min_le_right ..).trans (min_le_right ..)

#print axioms localize
end Theory05.Walsh.Grid
