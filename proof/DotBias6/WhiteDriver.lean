import DotBias6.WhiteWindow
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open TopologicalSpace SHEClosed.Actual

theorem walsh_mix_eq {n : ℕ} (W : WhiteNoise P F) {H : Fin n → Theory05.Walsh.Field Ω}
    (hp : ∀ i, PredictableField F (H i)) (hl : ∀ i, LocallySquareIntegrable P (H i))
    (b : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (pred_mix hp b) (local_mix hp hl b) t ω =
      project (sample W hp hl) b t ω := by
  obtain ⟨τ,hτ,hm⟩ := simultaneous W hp hl
  let X := localIntegral W (pred_mix hp b) (local_mix hp hl b)
  let Y := project (sample W hp hl) b
  have he (t : ℝ≥0) : X t =ᵐ[P] Y t := by
    filter_upwards [hτ.tendsto_top,ae_all_iff.mpr fun j =>
      stopped_mix (scalar W) hp hl b (hτ.isStoppingTime j) (hm j).1 t] with ω hw hw'
    obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have hn' : (t : WithTop ℝ≥0) ≤ τ n ω := le_of_lt hn
    have h : stoppedProcess X (τ n) t ω = stoppedProcess Y (τ n) t ω := hw' n
    rwa [stoppedProcess_eq_of_le hn',stoppedProcess_eq_of_le hn'] at h
  filter_upwards [ae_all_iff.mpr fun j => he (denseSeq ℝ≥0 j)] with ω hw
  have hc : Continuous (fun t => Y t ω) := by
    unfold Y project sample
    exact continuous_finsetSum _ fun i _ =>
      ((localIntegral_spec W (hp i) (hl i)).1.1 ω).const_mul _
  have h := Continuous.ext_on (denseRange_denseSeq ℝ≥0)
    ((localIntegral_spec W (pred_mix hp b) (local_mix hp hl b)).1.1 ω) hc
    (by rintro _ ⟨j,rfl⟩; exact hw j)
  exact fun t => congrFun h t

def whiteDriver (c : Scheme 2) (γ d : ℝ) (u v : Paths.Field Ω) : Theory05.Walsh.Field Ω :=
  fun t ω y => √2 * ((amplitude c γ u t ω y : ℝ) - (amplitude c γ v t ω y : ℝ)) / d

theorem white_driver_identity
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    ∃ (p : PredictableField F (whiteDriver c γ d u v))
      (l : LocallySquareIntegrable P (whiteDriver c γ d u v)),
      ∀ᵐ ω ∂P, ∀ t, ratio X Y d t ω = 1 + localIntegral W p l t ω := by
  obtain ⟨pu,lu,_,hX⟩ := RegularizedBounds.white_identity hx.data
    (Gaussian.root_input W (show ClockRoot.WhiteEquation W c γ μ X u from ⟨hx.data,hx.equation⟩))
  obtain ⟨pv,lv,_,hY⟩ := RegularizedBounds.white_identity hy.data
    (Gaussian.root_input W (show ClockRoot.WhiteEquation W c γ ν Y v from ⟨hy.data,hy.equation⟩))
  let H : Fin 2 → Theory05.Walsh.Field Ω :=
    ![Gaussian.integrand 1 (amplitude c γ u) 1,Gaussian.integrand 1 (amplitude c γ v) 1]
  let b : Fin 2 → ℝ := ![√2/d,-(√2/d)]
  have hp : ∀ i, PredictableField F (H i) := by
    intro i
    fin_cases i
    · exact pu
    · exact pv
  have hl : ∀ i, LocallySquareIntegrable P (H i) := by
    intro i
    fin_cases i
    · exact lu
    · exact lv
  have eq : whiteDriver c γ d u v = mix H b := by
    funext t ω y
    simp [whiteDriver,mix,b,H,Fin.sum_univ_two,Gaussian.integrand]
    ring
  rw [eq]
  refine ⟨pred_mix hp b,local_mix hp hl b,?_⟩
  filter_upwards [hX,hY,walsh_mix_eq W hp hl b] with ω hx' hy' hw t
  rw [hw,project,Fin.sum_univ_two]
  change (((X t ω).mass : ℝ) - ((Y t ω).mass : ℝ))/d =
    1 + (√2/d * localIntegral W pu lu t ω + -(√2/d) * localIntegral W pv lv t ω)
  rw [hx',hy']
  field_simp
  linarith

#print axioms walsh_mix_eq
#print axioms white_driver_identity
end DotBias6
