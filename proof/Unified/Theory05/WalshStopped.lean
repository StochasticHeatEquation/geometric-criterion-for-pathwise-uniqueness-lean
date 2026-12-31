import Unified.Theory05.WalshEnergy

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

/-- The two scalar stopping lemmas of SheTheorem.WalshStoppedEnergy.
This interface lets the finite-dimensional proof build on the pinned Foundation alone. -/
structure Scalar : Prop where
  agree : ∀ {K : Field Ω} {τ : Ω → WithTop ℝ≥0} (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (s : IsStoppingTime F τ)
    (g : Global P (stopField τ K)) (t : ℝ≥0),
    stoppedProcess (localIntegral W p l) τ t =ᵐ[P] ⇑(integralUpTo W (p.stopField s) g t)
  stopped : ∀ {K : Field Ω} {τ : Ω → WithTop ℝ≥0} (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (_ : IsStoppingTime F τ)
    (_ : Global P (stopField τ K)),
    Martingale (stoppedProcess (localIntegral W p l) τ) F P ∧
    Martingale (stoppedProcess (fun t ω => localIntegral W p l t ω ^ 2 - energy K t ω) τ) F P

variable {W} {H : Fin d → Field Ω} (law : Scalar W)
  (hp : ∀ i, PredictableField F (H i)) (hl : ∀ i, LocallySquareIntegrable P (H i))

def sample (W : WhiteNoise P F) (hp : ∀ i, PredictableField F (H i))
    (hl : ∀ i, LocallySquareIntegrable P (H i)) (i : Fin d) :=
  localIntegral W (hp i) (hl i)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem replace_mg {X Y : ℝ≥0 → Ω → ℝ} (hm : Martingale X F P)
    (he : ∀ t, X t =ᵐ[P] Y t) : Martingale Y F P := by
  apply hm.congr _ he
  intro t
  apply Measurable.stronglyMeasurable
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm.1 t).measurable hS)
  filter_upwards [he t] with ω hω
  exact show Y t ω ∈ S ↔ _ from by rw [← hω]; rfl

include law in
theorem stopped_mix (c : Fin d → ℝ) {τ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F τ)
    (hg : ∀ i, Global P (stopField τ (H i))) (t : ℝ≥0) :
    stoppedProcess (localIntegral W (pred_mix hp c) (local_mix hp hl c)) τ t =ᵐ[P]
      stoppedProcess (project (sample W hp hl) c) τ t := by
  have hf : Global P (stopField τ (mix H c)) := by rw [stop_mix]; exact global_mix hg c
  refine (law.agree _ _ hs hf t).trans ?_
  have he : integralUpTo W ((pred_mix hp c).stopField hs) hf t =
      ∑ i, c i • integralUpTo W ((hp i).stopField hs) (hg i) t := by
    refine Eq.trans ?_ (integral_mix W (fun i => (hp i).stopField hs) hg c t)
    congr 1
    exact stop_mix H c τ
  rw [he]
  refine (lp_mix c (fun i => integralUpTo W ((hp i).stopField hs) (hg i) t)).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => law.agree (hp i) (hl i) hs (hg i) t] with ω h
  unfold stoppedProcess project sample
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (h i).symm

def centered (M : Fin d → ℝ≥0 → Ω → ℝ) (H : Fin d → Field Ω)
    (c b : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :=
  project M c t ω * project M b t ω - gramPath H c b t ω

include law in
theorem stopped_square (c : Fin d → ℝ) {τ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F τ)
    (hg : ∀ i, Global P (stopField τ (H i))) :
    Martingale (stoppedProcess (project (sample W hp hl) c) τ) F P ∧
    Martingale (stoppedProcess (centered (sample W hp hl) H c c) τ) F P := by
  have hf : Global P (stopField τ (mix H c)) := by rw [stop_mix]; exact global_mix hg c
  obtain ⟨hX,hY⟩ := law.stopped (pred_mix hp c) (local_mix hp hl c) hs hf
  have he := stopped_mix law hp hl c hs hg
  refine ⟨replace_mg hX he,replace_mg hY ?_⟩
  intro t
  filter_upwards [he t,energy_gram hp hl c] with ω hx hb
  unfold stoppedProcess at hx ⊢
  simp only [centered,hx,hb,sq]

end Theory05.Walsh
