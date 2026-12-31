import DotBias6.WStoppedExp
import DotBias6.WExpMoment
import Unified.TailWhite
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

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}


open TopologicalSpace
variable {r : ℝ≥0} {G : Set Ω} {Q : Measure Ω}

theorem scalar_before (W : WhiteNoise P F) (p : PredictableField F H)
    (l : LocallySquareIntegrable P H) (J : Theory05.Walsh.Field Ω)
    (hz : ∀ s ≤ r, ∀ ω y, H s ω y = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ r, ∀ a, scalarProbe W p l J a t ω = 1 := by
  have h0 (t : ℝ≥0) : ∀ᵐ ω ∂P, localIntegral W p l (min t r) ω = 0 :=
    Tail.local_zero_before W p l fun s hs => hz s (hs.trans (min_le_right ..))
  filter_upwards [ae_all_iff.mpr fun n => h0 (denseSeq ℝ≥0 n)] with ω hw t ht a
  have he := (denseRange_denseSeq ℝ≥0).equalizer
    (((localIntegral_spec W p l).1.1 ω).comp (continuous_id.min (continuous_const (y:=r))))
    (continuous_const (y:=(0:ℝ))) (funext hw)
  have hM : localIntegral W p l t ω = 0 := by simpa [min_eq_left ht] using congrFun he t
  have hs : ∀ᵐ z ∂slab t, readAt H ω z = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=(t:ℝ))))]
      with z h
    exact hz _ ((Real.toNNReal_le_iff_le_coe.mpr h.2).trans ht) _ _
  have hE : energy H t ω = 0 := by
    rw [energy_eq p]
    exact integral_eq_zero_of_ae (hs.mono fun z h => by simp [h])
  have hc : cov H J t ω = 0 := by
    exact integral_eq_zero_of_ae (hs.mono fun z h => by simp [h])
  simp [scalarProbe,shiftedScalar,hM,hE,hc]

theorem scalarProbe_square_meas (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hm : ∀ a, Martingale (stoppedProcess (scalarProbe W p l J a) σ) F Q) (T : ℝ≥0) :
    Measurable (fun ω => ENNReal.ofReal ((shiftedScalar W p l J (timeCap (σ ω) T) ω)^2)) := by
  have h (a : ℝ) := (((hm a).1 T).measurable.mono (F.le T) le_rfl).log
  have he : Measurable (fun ω => shiftedScalar W p l J (timeCap (σ ω) T) ω) := by
    convert ((h 1).sub (h (-1))).div_const 2 using 1
    funext ω
    change _ = (log (scalarProbe W p l J 1 (timeCap (σ ω) T) ω) -
      log (scalarProbe W p l J (-1) (timeCap (σ ω) T) ω)) / 2
    simp only [scalarProbe,log_exp]
    ring
  exact (he.pow_const 2).ennreal_ofReal

theorem scalarProbe_square [IsProbabilityMeasure Q] (ha : Q ≪ P)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hr : r ≤ T) (hz : ∀ s ≤ r, ∀ ω y, H s ω y = 0) (hG : MeasurableSet[F r] G)
    (n : ℕ) (hn : σ ≤ energyStop H n)
    (hm : ∀ a, Martingale (stoppedProcess (scalarProbe W p l J a) σ) F Q) :
    (∫⁻ ω in G, ENNReal.ofReal ((shiftedScalar W p l J (timeCap (σ ω) T) ω)^2) ∂Q)
      ≤ 8 * ∫⁻ ω in G, pathEnergy H T ω ∂Q := by
  let U := fun a => stoppedProcess (scalarProbe W p l J a) σ T
  let Y := fun ω => min (realEnergy H T ω) (n:ℝ)
  have hy (ω) : 0 ≤ Y ω := le_min ENNReal.toReal_nonneg (Nat.cast_nonneg n)
  have hY : Integrable Y (Q.restrict G) :=
    integrable_of_le_of_le (((p.measurable_realEnergy T).mono (F.le T) le_rfl).min measurable_const).aestronglyMeasurable
      (ae_of_all _ hy) (ae_of_all _ fun ω => min_le_right ..) (integrable_const 0) (integrable_const _)
  have h1 (a) : (∫ ω in G, U a ω ∂Q) = ∫ _ in G, (1:ℝ) ∂Q := by
    refine ((hm a).setIntegral_eq hr hG).symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (ha.ae_le (scalar_before W p l J hz))] with ω hω
    exact hω (timeCap (σ ω) r) (WithTop.coe_le_coe.mp
      ((cap_coe _ _).le.trans (min_le_left ..))) a
  let a := 1/Real.sqrt (n+1)
  have ha' : 0 < a := by unfold a; positivity
  have ha2 : a^2 * n ≤ 1 := by
    rw [show a = 1/Real.sqrt (n+1) from rfl,div_pow,one_pow,Real.sq_sqrt (by positivity),
      div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine le_trans (mirror_mean ha' ((hm a).integrable T).integrableOn
    ((hm (-a)).integrable T).integrableOn hY (h1 a) (h1 (-a)) (ae_of_all _ hy) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (ha.ae_le (realEnergy_regular p l))] with ω hω
    let s := timeCap (σ ω) T
    have he : energy H s ω ≤ Y ω := by
      have hc : s ≤ T := WithTop.coe_le_coe.mp ((cap_coe _ _).le.trans (min_le_left ..))
      refine le_min (hω.2.1 hc) ?_
      have hb := energy_real_cap H n hn T ω
      change realEnergy (stopField σ H) T ω ≤ n at hb
      rw [realEnergy_stopField] at hb
      exact hb
    exact (mirror_bound a (shiftedScalar W p l J s ω) (energy H s ω)
      ((mul_le_mul_of_nonneg_left (he.trans (min_le_right ..)) (sq_nonneg a)).trans ha2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
        (sq_nonneg a))) (by norm_num))
  · exact mul_le_mul_right (lintegral_mono fun ω =>
      (ENNReal.ofReal_le_ofReal (min_le_left ..)).trans ENNReal.ofReal_toReal_le) _

#print axioms scalar_before
#print axioms scalarProbe_square
end DotBias6
