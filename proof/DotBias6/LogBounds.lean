import DotBias6.WhiteBefore
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open SheTheorem Theory05.Levy
variable {K H J : Theory05.Walsh.Field Ω} {ω : Ω} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {τ σ : Ω → WithTop ℝ≥0}

theorem cut_bounded (h : Bounded X q F P C) (ht : IsStoppingTime F τ) :
    Bounded (stoppedProcess X τ) (stoppedProcess q τ) F P C := by
  refine ⟨Grid.sample h.hx (h.paths.mono fun ω H => H.1) ht,
    Grid.sample h.hs ?_ ht,zero_stop h.x0 _,zero_stop h.q0 _,h.pos,?_⟩
  · filter_upwards [h.paths] with ω H using (H.1.pow 2).sub H.2.1
  · filter_upwards [h.paths] with ω H
    exact ⟨path_stop H.1 _,path_stop H.2.1 _,H.2.2.1.comp (cap_mono (τ ω)),
      fun t => H.2.2.2 (timeCap (τ ω) t)⟩

theorem shorten (h : Bounded (stoppedProcess X σ) (stoppedProcess q σ) F P C)
    (ht : IsStoppingTime F τ) (hle : τ ≤ σ) :
    Bounded (stoppedProcess X τ) (stoppedProcess q τ) F P C := by
  rw [← stoppedProcess_stoppedProcess_of_le_right (u:=X) hle,
      ← stoppedProcess_stoppedProcess_of_le_right (u:=q) hle]
  exact cut_bounded h ht

theorem local_bounds (W : WhiteNoise P F) (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) :
    ∃ ρ, IsLocalizingSequence F ρ P ∧ ∀ n,
      Bounded (stoppedProcess (localIntegral W p l) (ρ n))
        (stoppedProcess (realEnergy K) (ρ n)) F P n := by
  obtain ⟨hc,hz,ha,hl,_⟩ := localIntegral_spec W p l
  obtain ⟨hq,hp,hr,hs⟩ := localIntegral_bracket W p l
  exact localize hz hq (fun t => (ha t).measurable)
    (fun t => (hp.stronglyAdapted t).measurable) (ae_of_all _ hc.1)
    (hr.mono fun ω H => ⟨H.1,H.2.1⟩) hl hs

theorem sum_integrals (W : WhiteNoise P F) (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (j : PredictableField F J)
    (f : LocallySquareIntegrable P J) :
    ∃ (hp : PredictableField F (K + J)) (hl : LocallySquareIntegrable P (K + J)),
      ∀ᵐ ω ∂P, ∀ t, localIntegral W hp hl t ω =
        localIntegral W p l t ω + localIntegral W j f t ω := by
  let H : Fin 2 → Theory05.Walsh.Field Ω := ![K,J]
  have hp : ∀ i, PredictableField F (H i) := by
    intro i; fin_cases i
    · exact p
    · exact j
  have hl : ∀ i, LocallySquareIntegrable P (H i) := by
    intro i; fin_cases i
    · exact l
    · exact f
  have e : K + J = mix H (fun _ => 1) := by
    funext t ω y
    simp [mix,H,Fin.sum_univ_two]
  rw [e]
  refine ⟨pred_mix hp _,local_mix hp hl _,?_⟩
  filter_upwards [walsh_mix_eq W hp hl (fun _ => 1)] with ω h t
  rw [h,project,Fin.sum_univ_two,one_mul,one_mul]
  rfl

#print axioms local_bounds
#print axioms shorten
#print axioms sum_integrals
end DotBias6.LogGrid
