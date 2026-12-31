import Unified.Local17.ZoomEnergy

/-! Assemble the Gaussian equation, separating the exact stochastic integral
identity needed for deterministic times from path and weak-test arguments. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open Gaussian TopologicalSpace
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

def TestWalsh (W : WhiteNoise P F) (hT : 0 < T) (x γ k : ℝ) (u : Paths.Field Ω) : Prop :=
  ∀ f : ℝ → ℝ, IsTest f →
    let H := integrand γ u (fun p => pullTest T x f p.2)
    let G := integrand γ (field T k x u) (fun p => f p.2)
    ∀ (p : PredictableField F H) (l : LocallySquareIntegrable P H)
      (q : PredictableField (changed F hT) G) (j : LocallySquareIntegrable P G)
      (t : ℝ≥0), ∀ᵐ w ∂P, localIntegral (noise W hT x) q j t w =
        (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w

theorem white_weak_of_walsh (hT : 0 < T) (x : ℝ) (sol : Gaussian.WeakSolution W γ μ X u)
    (walsh : TestWalsh W hT x γ (powerIndex 2 γ) u) :
    let k := powerIndex 2 γ
    Gaussian.WeakSolution (noise W hT x) γ (focus T k x μ) (process T k x X) (field T k x u) := by
  intro k
  have path := transformed_paths hT k x (SHEClosed.Actual.Regularity.gaussian_paths sol)
  refine ⟨sol.admissible,path.weakData,?_⟩
  intro f hf
  let H := integrand γ u (fun p => pullTest T x f p.2)
  let G := integrand γ (field T k x u) (fun p => f p.2)
  have hf' := isTest hT x hf
  have p : PredictableField F H := predictable_integrand sol.paths.predictable γ
    (hf'.1.continuous.measurable.comp measurable_snd)
  have q : PredictableField (changed F hT) G := predictable_integrand path.predictable γ
    (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,a⟩ := sol.equation _ hf'
  have j : LocallySquareIntegrable P G := local_energy hT (spatial_integrand hT k γ x f u) l
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  filter_upwards [a,ae_all_iff.mpr fun n => walsh f hf p l q j (denseSeq ℝ≥0 n)] with w hw he
  have eq : ∀ t, localIntegral (noise W hT x) q j t w =
        (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (noise W hT x) q j).1.1 w)
      (continuous_const.mul (((localIntegral_spec W p l).1.1 w).comp
        (continuous_const.mul continuous_id))) (funext he))
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  ring

theorem white_solution_of_walsh (hT : 0 < T) (x : ℝ) (sol : Gaussian.Solution W γ μ X u)
    (walsh : TestWalsh W hT x γ (powerIndex 2 γ) u) :
    let k := powerIndex 2 γ
    Gaussian.Solution (noise W hT x) γ (focus T k x μ) (process T k x X) (field T k x u) :=
  (SHEClosed.Actual.Regularity.gaussian_iff
    (Rescale.focusNonzero (NNReal.coe_pos.mpr hT) _ _ sol.nonzero)).mpr
    (white_weak_of_walsh hT x sol.weakSolution walsh)

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.TestWalsh
#print axioms Unified.Local17.Zoom.TestWalsh
#check Unified.Local17.Zoom.white_weak_of_walsh
#print axioms Unified.Local17.Zoom.white_weak_of_walsh
#check Unified.Local17.Zoom.white_solution_of_walsh
#print axioms Unified.Local17.Zoom.white_solution_of_walsh
