import Unified.DotTakeover.ShapeStableRemove
import Unified.Theory09.Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeCutoff
open Unified.Theory09 Unified.Stable.Laplace Unified.DotTakeover.ShapeStableRemove Unified.DotTakeover.ShapeStableMean Unified.DotTakeover.ShapeStableBand

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}

theorem compact_deriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hc : Continuous (fderiv ℝ f)) (hs : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C :=
  (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hc

theorem compact_bounded_derivatives (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, BoundedDerivatives φ B := by
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  obtain ⟨C,hC⟩ := compact_deriv_bound (hφ.continuous_fderiv (by norm_num)) hc
  obtain ⟨D,hD⟩ := compact_deriv_bound (hDφ.continuous_fderiv (by norm_num)) (hc.fderiv (𝕜 := ℝ))
  refine ⟨max C D, ⟨hφ,?_,?_⟩⟩
  · intro x
    exact (hC x).trans (le_max_left C D)
  · intro x
    exact (hD x).trans (le_max_right C D)

def vectorBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ι → ℝ) :=
  ⟨R,R+1,hR,lt_add_one R⟩

def vectorCut (φ : (ι → ℝ) → ℝ) (R : ℝ) (hR : 0 < R) (x : ι → ℝ) :=
  vectorBump (ι := ι) R hR x * φ x

theorem vectorCut_bounded (hφ : ContDiff ℝ 2 φ) (R : ℝ) (hR : 0 < R) :
    ∃ B : ℝ, BoundedDerivatives (vectorCut φ R hR) B := by
  have hc : ContDiff ℝ 2 (vectorCut φ R hR) := (vectorBump (ι := ι) R hR).contDiff.mul hφ
  have hs : HasCompactSupport (vectorCut φ R hR) := (vectorBump (ι := ι) R hR).hasCompactSupport.mul_right (f' := φ)
  exact compact_bounded_derivatives hc hs

theorem vectorCut_eq_local (R : ℝ) (hR : 0 < R) {x : ι → ℝ} (hx : ‖x‖ < R) :
    vectorCut φ R hR =ᶠ[𝓝 x] φ := by
  filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy
  have hh : vectorBump (ι := ι) R hR y = 1 := (vectorBump (ι := ι) R hR).one_of_mem_closedBall (x := y)
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact hy.le)
  simp [vectorCut,hh]

theorem vectorCut_jets (R : ℝ) (hR : 0 < R) {x : ι → ℝ} (hx : ‖x‖ < R) :
    vectorCut φ R hR x = φ x ∧
      fderiv ℝ (vectorCut φ R hR) x = fderiv ℝ φ x ∧
      fderiv ℝ (fderiv ℝ (vectorCut φ R hR)) x = fderiv ℝ (fderiv ℝ φ) x := by
  have he := vectorCut_eq_local (φ := φ) R hR hx
  exact ⟨he.eq_of_nhds,he.fderiv_eq,he.fderiv.fderiv_eq⟩

theorem vectorCut_abs (R : ℝ) (hR : 0 < R) (x : ι → ℝ) :
    |vectorCut φ R hR x| ≤ |φ x| := by
  rw [vectorCut,abs_mul,abs_of_nonneg (vectorBump (ι := ι) R hR).nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) (vectorBump (ι := ι) R hR).le_one

#print axioms compact_bounded_derivatives
#print axioms vectorCut_bounded
#print axioms vectorCut_jets
#print axioms vectorCut_abs

def cutTest (n : ℕ) : ℝ → ℝ := cut ((n:ℝ)+1)

theorem cutTest_smooth (n : ℕ) : Gaussian.IsTest (cutTest n) := by
  obtain ⟨h₁,h₂,_⟩ := cut_data (R := (n:ℝ)+1) (by linarith [(show 0 ≤ (n:ℝ) by positivity)] : 1 ≤ (n:ℝ)+1)
  exact ⟨h₁,h₂⟩

theorem cutTest_unit (n : ℕ) (x : ℝ) : 0 ≤ cutTest n x ∧ cutTest n x ≤ 1 :=
  ⟨baseCut.nonneg,baseCut.le_one⟩

theorem cutTest_second_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n x, ‖deriv (deriv (cutTest n)) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := cut_uniform
  refine ⟨C,zero_le_one.trans hC,fun n x => ?_⟩
  exact (Real.norm_eq_abs _).trans_le ((h C le_rfl ((n:ℝ)+1) (by linarith [(show 0 ≤ (n:ℝ) by positivity)])).2.2.bound x)

theorem cutTest_one_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, cutTest n x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ((cut_data (R := (n:ℝ)+1) (by linarith [(show 0 ≤ (n:ℝ) by positivity)] : 1 ≤ (n:ℝ)+1)).2.2.inner x)
    ((hN.trans_le (Nat.cast_le.mpr hn)).trans_le (by linarith))

theorem cutPair_tendsto (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => Gaussian.pair ν (cutTest n)) atTop (𝓝 (ν.mass:ℝ)) := by
  have hlim : ∀ᵐ x ∂(ν : Measure ℝ), Tendsto (fun n => cutTest n x) atTop (𝓝 1) :=
    ae_of_all _ fun x => tendsto_const_nhds.congr' ((cutTest_one_eventually x).mono fun _ h => h.symm)
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (cutTest_smooth n).1.continuous.measurable.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (cutTest_unit n x).1]; exact (cutTest_unit n x).2) hlim
  have he : (∫ x, (1:ℝ) ∂(ν : Measure ℝ)) = (ν.mass:ℝ) := by
    rw [integral_const,smul_eq_mul,mul_one,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [he] at h
  exact h

def unitEval : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem unitEval_bounded : BoundedDerivatives (fun x : Unit → ℝ => unitEval x) (‖unitEval‖+1) := by
  refine ⟨unitEval.contDiff,?_,?_⟩
  · intro x
    rw [unitEval.fderiv]
    exact le_add_of_nonneg_right zero_le_one
  · intro x
    have eq : fderiv ℝ (fun x : Unit → ℝ => unitEval x) = fun _ => unitEval :=
      funext fun x => unitEval.fderiv
    rw [eq]
    change ‖fderiv ℝ (Function.const (Unit → ℝ) unitEval) x‖ ≤ _
    rw [fderiv_const]
    simp only [Pi.zero_apply]
    change ‖(0 : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ))‖ ≤ _
    exact (le_of_eq (show ‖(0 : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ))‖ = 0 from ContinuousLinearMap.opNorm_zero)).trans (add_nonneg (norm_nonneg _) zero_le_one)

theorem unitEval_error (y z : Unit → ℝ) :
    vectorError (fun x : Unit → ℝ => unitEval x) y z = 0 := by
  simp [vectorError,unitEval.fderiv,map_add]

#print axioms cutTest_smooth
#print axioms cutTest_second_bound
#print axioms cutPair_tendsto
#print axioms unitEval_bounded
#print axioms unitEval_error

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F}
  {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

theorem stopped_heat_abs_bound (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hder : ∀ y, ‖deriv (deriv f) y‖ ≤ C)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap) (ω : Ω) :
    ‖∫ s in (0:ℝ)..(T:ℝ), bandHeat X θ (fun _ : Unit => f) ω s ()‖ ≤
      (1/2:ℝ)*C*(cap:ℝ)*T := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  have hb : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) T)),
      ‖bandHeat X θ (fun _ : Unit => f) ω s ()‖ ≤ (1/2:ℝ)*C*(cap:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (θ ω:ℝ) from ae_iff.mpr (by simp))] with s hs hne
    by_cases hle : s ≤ (θ ω:ℝ)
    · have hlt : s.toNNReal < θ ω := by
        rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
        exact lt_of_le_of_ne hle hne
      have hmass : ((X s.toNNReal ω).mass : ℝ) ≤ cap := by
        by_contra H
        exact (hlt.trans_le (hcap ω)).not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr (lt_of_not_ge H)))
      rw [bandHeat,indicator_of_mem hle,halfDrift,Gaussian.drift,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      have hB := (Clock.pairing_bound hder (X s.toNNReal ω)).trans (mul_le_mul_of_nonneg_left hmass hC)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
    · rw [bandHeat,indicator_of_notMem hle,norm_zero]
      positivity
  refine (norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
    sub_zero,ENNReal.ofReal_coe_nnreal,ENNReal.coe_toReal]

theorem stable_shapeStop_totalMass_integrable (S : LocalSolution D γ μ X u)
    (A : ℝ) (hA : 0 < A) (cap : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    Integrable (fun ω => ((X (θ ω) ω).mass:ℝ)) P := by
  intro σ θ
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθeq (ω) : (θ ω : WithTop ℝ≥0) = σ ω := endTime_eq ht ω
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,hθeq]
    exact hs ω
  obtain ⟨C,hC,hCder⟩ := cutTest_second_bound
  let Y := fun n ω => Gaussian.pair (X (θ ω) ω) (cutTest n)
  let Z := fun ω => ((X (θ ω) ω).mass:ℝ)
  let H := fun n ω => ∫ s in (0:ℝ)..(T:ℝ), bandHeat X θ (fun _ : Unit => cutTest n) ω s ()
  have hY (n : ℕ) : Integrable (Y n) P ∧ Integrable (H n) P ∧
      (∫ ω, Y n ω ∂P) = Gaussian.pair μ (cutTest n) + ∫ ω, H n ω ∂P := by
    obtain ⟨hy,hj,hh,he⟩ := stable_shapeStop_nonlinear_mean (φ := fun x : Unit → ℝ => unitEval x) S
      (b := fun _ : Unit => cutTest n) (fun _ => cutTest_smooth n) A hA cap T t unitEval_bounded
    change Integrable (Y n) P at hy
    have hhe (ω) : (∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ (fun x : Unit → ℝ => unitEval x) (pastVector X (fun _ : Unit => cutTest n) ω (s.toNNReal,0,0))
        (bandHeat X θ (fun _ : Unit => cutTest n) ω s)) = H n ω := by
      congr 1
      funext s
      rw [unitEval.fderiv]
      rfl
    have hzero : markError X γ u (fun _ : Unit => cutTest n) (fun x : Unit → ℝ => unitEval x) = fun _ _ => 0 :=
      funext fun ω => funext fun p => unitEval_error _ _
    let Hraw := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ (fun x : Unit → ℝ => unitEval x) (pastVector X (fun _ : Unit => cutTest n) ω (s.toNNReal,0,0))
        (bandHeat X θ (fun _ : Unit => cutTest n) ω s)
    change Integrable Hraw P at hh
    change (∫ ω, Y n ω ∂P) = Gaussian.pair μ (cutTest n) + (∫ ω, Hraw ω ∂P) +
      ∫ ω, markBill (fun _ => intensity a) θ (markError X γ u (fun _ : Unit => cutTest n) (fun x : Unit → ℝ => unitEval x)) ω ∂P at he
    have hr : Hraw = H n := funext hhe
    rw [hr] at he hh
    rw [hzero] at he
    simp only [markBill,integral_zero,add_zero] at he
    exact ⟨hy,hh,he⟩
  have hBound (n : ℕ) : (∫ ω, Y n ω ∂P) ≤ (μ.mass:ℝ)+(1/2:ℝ)*C*(cap:ℝ)*T := by
    rw [(hY n).2.2]
    have hinit : Gaussian.pair μ (cutTest n) ≤ (μ.mass:ℝ) := by
      unfold Gaussian.pair
      have hb := Clock.pairing_bound (B := 1) (fun y => by rw [Real.norm_of_nonneg (cutTest_unit n y).1]; exact (cutTest_unit n y).2) μ
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
    have hHeat : (∫ ω, H n ω ∂P) ≤ (1/2:ℝ)*C*(cap:ℝ)*T := by
      have hb := (norm_integral_le_of_norm_le_const (μ := P) (C := (1/2:ℝ)*C*(cap:ℝ)*T)
        (ae_of_all _ fun ω => stopped_heat_abs_bound (cutTest n) hC (hCder n) cap hcap ω))
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
    exact add_le_add hinit hHeat
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)) :=
    ae_of_all _ fun ω => cutPair_tendsto (X (θ ω) ω)
  have hZM := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hY n).1.aestronglyMeasurable) hlim
  refine ⟨hZM,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => NNReal.coe_nonneg _)).mpr ?_⟩
  let B := ENNReal.ofReal ((μ.mass:ℝ)+(1/2:ℝ)*C*(cap:ℝ)*T)
  have hF (n) : AEMeasurable (fun ω => ENNReal.ofReal (Y n ω)) P := (hY n).1.aemeasurable.ennreal_ofReal
  have hYnonneg (n : ℕ) (ω : Ω) : 0 ≤ Y n ω := integral_nonneg fun x => (cutTest_unit n x).1
  have hFbound (n) : (∫⁻ ω, ENNReal.ofReal (Y n ω) ∂P) ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hY n).1 (ae_of_all _ (hYnonneg n))]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hF).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hFbound))))) ENNReal.ofReal_lt_top
  filter_upwards [hlim] with ω hw
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hw).liminf_eq.ge

#print axioms stopped_heat_abs_bound
#print axioms stable_shapeStop_totalMass_integrable

open scoped ContDiff in
structure BoundedTest (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounds : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖f y‖ ≤ B ∧ ‖deriv f y‖ ≤ B ∧ ‖deriv (deriv f) y‖ ≤ B

def cutApprox (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := cutTest n * f

theorem cutApprox_test {f : ℝ → ℝ} (hf : BoundedTest f) (n : ℕ) : Gaussian.IsTest (cutApprox f n) :=
  ⟨(cutTest_smooth n).1.mul hf.smooth,(cutTest_smooth n).2.mul_right⟩

theorem cutApprox_local {f : ℝ → ℝ} (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutApprox f n =ᶠ[𝓝 x] f := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : |x| < (n:ℝ)+1 := (hN.trans_le (Nat.cast_le.mpr hn)).trans_le (by linarith)
  filter_upwards [(continuous_abs.tendsto x).eventually (gt_mem_nhds hx)] with y hy
  have hc : cutTest n y = 1 := (cut_data (R := (n:ℝ)+1)
    (by linarith [(show 0 ≤ (n:ℝ) by positivity)])).2.2.inner y hy
  simp [cutApprox,Pi.mul_apply,hc]

theorem cutApprox_jets {f : ℝ → ℝ} (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutApprox f n x = f x ∧
      deriv (cutApprox f n) x = deriv f x ∧
      deriv (deriv (cutApprox f n)) x = deriv (deriv f) x := by
  filter_upwards [cutApprox_local (f := f) x] with n hn
  exact ⟨hn.eq_of_nhds,hn.deriv_eq,hn.deriv.deriv_eq⟩

theorem cutApprox_dd {f : ℝ → ℝ} (hf : BoundedTest f) (n : ℕ) (y : ℝ) :
    deriv (deriv (cutApprox f n)) y =
      deriv (deriv (cutTest n)) y * f y + 2 * deriv (cutTest n) y * deriv f y +
        cutTest n y * deriv (deriv f) y := by
  have hc := (cutTest_smooth n).1
  have hf' := hf.smooth
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have heq : deriv (cutApprox f n) = fun x => deriv (cutTest n) x * f x + cutTest n x * deriv f x := by
    funext x
    exact deriv_mul (hc.differentiable (by simp) x) (hf'.differentiable (by simp) x)
  rw [heq]
  change deriv ((deriv (cutTest n))*f + (cutTest n)*deriv f) y = _
  rw [deriv_add ((hc'.differentiable (by simp) y).mul (hf'.differentiable (by simp) y))
    ((hc.differentiable (by simp) y).mul (hf''.differentiable (by simp) y)),
    deriv_mul (hc'.differentiable (by simp) y) (hf'.differentiable (by simp) y),
    deriv_mul (hc.differentiable (by simp) y) (hf''.differentiable (by simp) y)]
  ring

theorem cutApprox_uniform_bounds {f : ℝ → ℝ} (hf : BoundedTest f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ y, ‖f y‖ ≤ B ∧ ‖deriv (deriv f) y‖ ≤ B) ∧
      ∀ n y, ‖cutApprox f n y‖ ≤ B ∧ ‖deriv (deriv (cutApprox f n)) y‖ ≤ B := by
  obtain ⟨C,hC,hfB⟩ := hf.bounds
  obtain ⟨L,hL,hcut⟩ := cut_uniform
  have hL₀ := zero_le_one.trans hL
  let B := 4*L*C
  have hB : 0 ≤ B := by positivity
  have hCB : C ≤ B := by nlinarith
  refine ⟨B,hB,fun y => ⟨((hfB y).1).trans hCB,((hfB y).2.2).trans hCB⟩,?_⟩
  intro n y
  obtain ⟨h₀,h₁,h₂⟩ := hcut L le_rfl ((n:ℝ)+1) (by linarith [show 0 ≤ (n:ℝ) by positivity])
  have hc₁ : ‖deriv (cutTest n) y‖ ≤ L := (Real.norm_eq_abs _).trans_le (h₁.bound y)
  have hc₂ : ‖deriv (deriv (cutTest n)) y‖ ≤ L := (Real.norm_eq_abs _).trans_le (h₂.bound y)
  have hc : ‖cutTest n y‖ ≤ L := (Real.norm_eq_abs _).trans_le (h₀.bound y)
  constructor
  · rw [cutApprox,Pi.mul_apply,norm_mul,Real.norm_of_nonneg (cutTest_unit n y).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (cutTest_unit n y).2).trans (hfB y).1).trans hCB
  · rw [cutApprox_dd hf]
    have h1 := mul_le_mul hc₂ (hfB y).1 (norm_nonneg _) hL₀
    have h2 := mul_le_mul hc₁ (hfB y).2.1 (norm_nonneg _) hL₀
    have h3 := mul_le_mul hc (hfB y).2.2 (norm_nonneg _) hL₀
    calc
      _ ≤ ‖deriv (deriv (cutTest n)) y * f y + 2 * deriv (cutTest n) y * deriv f y‖ +
          ‖cutTest n y * deriv (deriv f) y‖ := norm_add_le _ _
      _ ≤ (‖deriv (deriv (cutTest n)) y * f y‖ + ‖2 * deriv (cutTest n) y * deriv f y‖) +
          ‖cutTest n y * deriv (deriv f) y‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ B := by
        simp only [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] 
        dsimp only [B]
        linarith

theorem cutApprox_pair_tendsto {f : ℝ → ℝ} (hf : BoundedTest f) (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => Gaussian.pair ν (cutApprox f n)) atTop (𝓝 (Gaussian.pair ν f)) ∧
    Tendsto (fun n => Gaussian.pair ν (deriv (deriv (cutApprox f n)))) atTop
      (𝓝 (Gaussian.pair ν (deriv (deriv f)))) := by
  obtain ⟨B,_,_,hB⟩ := cutApprox_uniform_bounds hf
  constructor
  · exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (cutApprox_test hf n).1.continuous.measurable.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => (hB n y).1)
      (ae_of_all _ fun y => tendsto_const_nhds.congr' ((cutApprox_jets (f := f) y).mono fun _ h => h.1.symm))
  · exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (second_test (cutApprox_test hf n)).1.continuous.measurable.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => (hB n y).2)
      (ae_of_all _ fun y => tendsto_const_nhds.congr' ((cutApprox_jets (f := f) y).mono fun _ h => h.2.2.symm))

#print axioms cutApprox_test
#print axioms cutApprox_jets
#print axioms cutApprox_dd
#print axioms cutApprox_uniform_bounds
#print axioms cutApprox_pair_tendsto
theorem markSpent_meas_bound (hu : Paths.PredictableField F.predictable u)
    {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B)
    (hγ : 0 ≤ γ) (ω : Ω) (t : ℝ≥0) :
    spent a (fun z => markField γ u f z.1 z.2) ω t ≤
      (BridgeScale.C a * (ENNReal.ofReal B) ^ a.val) *
      pathEnergy (rootRate u (a.val*γ)) t ω := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ha : 0 ≤ a.val := (zero_lt_one.trans a.property.1).le
  have hsplit : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hp' : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hp']
  have ht : {p : Point | p.1 ≤ t} = before t := rfl
  unfold spent
  rw [ht,Measure.restrict_congr_set hsplit,intensity,← Measure.restrict_prod_eq_prod_univ]
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext; simp
  have hm : Measure.map NNReal.toReal
      (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0:ℝ) (t:ℝ)) := by
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have hmeas : Measurable (fun p : Point => Stable.cost (markField γ u f ω p)) := cost_cont.measurable.comp (markField_measurable hu γ hf ω)
  change (∫⁻ p : Point, Stable.cost (markField γ u f ω p) ∂(((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)).prod (volume.prod (marks a))) ≤ _
  rw [lintegral_prod _ hmeas.aemeasurable, pathEnergy_power hu (mul_nonneg ha hγ),
    Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable]
  rw [← hm, he.lintegral_map]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
    (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)).ne]
  apply lintegral_mono
  intro r
  change (∫⁻ p : ℝ × ℝ, Stable.cost (markField γ u f ω (r,p)) ∂volume.prod (marks a)) ≤ _
  have hsec : Measurable (fun p : ℝ × ℝ => Stable.cost (markField γ u f ω (r,p))) := hmeas.comp (measurable_prodMk_left (x := r))
  rw [lintegral_prod _ hsec.aemeasurable]
  change _ ≤ (BridgeScale.C a * (ENNReal.ofReal B)^a.val) * ∫⁻ y : ℝ, Clock.power u (a.val*γ) ω ((r:ℝ),y)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
    (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)).ne]
  apply lintegral_mono
  intro y
  simp only [markField,Clock.power,Real.toNNReal_coe]
  rw [BridgeScale.cost_scale]
  have hn : 0 ≤ (u r ω y : ℝ)^γ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hb : ‖f y * (u r ω y : ℝ)^γ‖ₑ ^ a.val ≤
      (ENNReal.ofReal B)^a.val * ENNReal.ofReal ((u r ω y : ℝ)^(a.val*γ)) := by
    rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hn,ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ ha,
      ENNReal.ofReal_rpow_of_nonneg hn ha,← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ a.val]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hB y)) ha) _
  rw [mul_assoc]
  gcongr
  simpa only [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (u r ω y)) (mul_nonneg ha hγ), ENNReal.ofReal_coe_nnreal] using hb


#print axioms markSpent_meas_bound

def cutFamily (b : ι → ℝ → ℝ) (n : ℕ) : ι → ℝ → ℝ := fun i => cutApprox (b i) n

theorem cutFamily_bounds {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i y, ‖b i y‖ ≤ C ∧ ‖deriv (deriv (b i)) y‖ ≤ C) ∧
      ∀ n i y, ‖cutFamily b n i y‖ ≤ C ∧ ‖deriv (deriv (cutFamily b n i)) y‖ ≤ C := by
  classical
  choose B hB h₁ h₂ using fun i => cutApprox_uniform_bounds (hb i)
  let C := ∑ i, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  have hle (i) : B i ≤ C := Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i)
  exact ⟨C,hC,fun i y => ⟨((h₁ i y).1).trans (hle i),((h₁ i y).2).trans (hle i)⟩,
    fun n i y => ⟨((h₂ i n y).1).trans (hle i),((h₂ i n y).2).trans (hle i)⟩⟩

theorem pairVector_bound (b : ι → ℝ → ℝ) (ν : FiniteMeasure ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i y, ‖b i y‖ ≤ C) :
    ‖fun i => Gaussian.pair ν (b i)‖ ≤ C * (ν.mass:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (NNReal.coe_nonneg _))).mpr
  intro i
  exact Clock.pairing_bound (hb i) ν

theorem pairVector_cut_tendsto {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (ν : FiniteMeasure ℝ) :
    Tendsto (fun n (i : ι) => Gaussian.pair ν (cutFamily b n i)) atTop
      (𝓝 (fun i => Gaussian.pair ν (b i))) ∧
    Tendsto (fun n (i : ι) => Gaussian.pair ν (deriv (deriv (cutFamily b n i)))) atTop
      (𝓝 (fun i => Gaussian.pair ν (deriv (deriv (b i))))) :=
  ⟨tendsto_pi_nhds.mpr fun i => (cutApprox_pair_tendsto (hb i) ν).1,
    tendsto_pi_nhds.mpr fun i => (cutApprox_pair_tendsto (hb i) ν).2⟩

theorem markVector_env_bound {b : ι → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i y, ‖b i y‖ ≤ C) (ω : Ω) (p : Point) :
    ‖markVector γ u b (ω,p)‖ ≤ markField γ u (fun _ => C) ω p := by
  have hn : 0 ≤ (u p.1 ω p.2.1:ℝ)^γ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hm : 0 ≤ max p.2.2 0 := le_max_right _ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC hn) hm)).mpr
  intro i
  change ‖markField γ u (b i) ω p‖ ≤ _
  rw [markField,norm_mul,norm_mul,Real.norm_of_nonneg hn,Real.norm_of_nonneg hm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb i _) hn) hm

theorem markVector_cut_tendsto {b : ι → ℝ → ℝ} (ω : Ω) (p : Point) :
    Tendsto (fun n => markVector γ u (cutFamily b n) (ω,p)) atTop
      (𝓝 (markVector γ u b (ω,p))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [cutApprox_jets (f:=b i) p.2.1] with n hn
  simp [markVector,markField,cutFamily,hn.1]

theorem envelope_paid (S : LocalSolution D γ μ X u) (C : ℝ) (hC : 0 ≤ C)
    (A : ℝ) (cap : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ ω,
      spent a (fun z => markField γ u (fun _ => C) z.1 z.2) ω (θ ω) ≤ B := by
  intro σ θ
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1
  have ha : 0 ≤ a.val := (zero_lt_one.trans a.property.1).le
  let B := (BridgeScale.C a * (ENNReal.ofReal C)^a.val) * (cap:ℝ≥0∞)
  refine ⟨B, ENNReal.mul_lt_top (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
    (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)) (ENNReal.natCast_lt_top cap),?_⟩
  intro ω
  have ht (ω) : σ ω ≤ T :=
    ((min_le_right ..).trans (min_le_left ..)).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθeq : (θ ω : WithTop ℝ≥0) = σ ω := endTime_eq ht ω
  have hrate : (θ ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (a.val*γ)) cap ω := by
    rw [hθeq]
    exact (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have hm := markSpent_meas_bound (a := a) S.paths.predictable (f := fun _ => C) measurable_const C
    (fun _ => (Real.norm_of_nonneg hC).le) hγ ω (θ ω)
  exact hm.trans (mul_le_mul_right (pathEnergy_le ω hrate) _)

#print axioms cutFamily_bounds
#print axioms pairVector_bound
#print axioms pairVector_cut_tendsto
#print axioms markVector_env_bound
#print axioms markVector_cut_tendsto
#print axioms envelope_paid

theorem uncut_terminal_mean {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i))
    (h : BoundedDerivatives φ M) (hMass : Integrable (fun ω => ((X (θ ω) ω).mass:ℝ)) P)
    (hInt : ∀ n, Integrable (fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (cutFamily b n i))) P) :
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let Yn := fun n ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (cutFamily b n i))
    Integrable Y P ∧ Tendsto (fun n => ∫ ω, Yn n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  intro Y Yn
  obtain ⟨C,hC,hb₀,hcn⟩ := cutFamily_bounds hb
  have hM := (norm_nonneg _).trans (h.first 0)
  let B := fun ω => |φ 0| + (M*C)*((X (θ ω) ω).mass:ℝ)
  have hBi : Integrable B P := (integrable_const _).add (hMass.const_mul _)
  have hbound (c : ι → ℝ → ℝ) (hc : ∀ i y, ‖c i y‖ ≤ C) (ω : Ω) :
      ‖φ (fun i => Gaussian.pair (X (θ ω) ω) (c i))‖ ≤ B ω := by
    let z := fun i => Gaussian.pair (X (θ ω) ω) (c i)
    have hh := jump_norm_bound h 0 z
    rw [zero_add] at hh
    have hj := (pairVector_bound c (X (θ ω) ω) hC hc)
    calc
      ‖φ z‖ = ‖φ z - φ 0 + φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ z - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
      _ ≤ M * ‖z‖ + |φ 0| := add_le_add hh (by rw [Real.norm_eq_abs])
      _ ≤ B ω := by
        have he := mul_le_mul_of_nonneg_left hj hM
        dsimp only [B]
        nlinarith
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)) :=
    ae_of_all _ fun ω => (h.smooth.continuous.tendsto _).comp (pairVector_cut_tendsto hb (X (θ ω) ω)).1
  have hYm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable) hlim
  refine ⟨hBi.mono' hYm (ae_of_all _ (hbound b (fun i y => (hb₀ i y).1))),?_⟩
  exact tendsto_integral_of_dominated_convergence B (fun n => (hInt n).aestronglyMeasurable)
    hBi (fun n => ae_of_all _ (hbound (cutFamily b n) (fun i y => (hcn n i y).1))) hlim

#print axioms uncut_terminal_mean

theorem cutHeat_family_bound {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i))
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ n i y, ‖deriv (deriv (cutFamily b n i)) y‖ ≤ C)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap) :
    ∀ ω, ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) T)), ∀ n,
      ‖bandHeat X θ (cutFamily b n) ω s‖ ≤ (1/2:ℝ)*C*(cap:ℝ) := by
  intro ω
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (θ ω:ℝ) from ae_iff.mpr (by simp))] with s hs hne n
  by_cases hle : s ≤ (θ ω:ℝ)
  · have hlt : s.toNNReal < θ ω := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
      exact lt_of_le_of_ne hle hne
    have hmass : ((X s.toNNReal ω).mass : ℝ) ≤ cap := by
      by_contra H
      exact (hlt.trans_le (hcap ω)).not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr (lt_of_not_ge H)))
    have he : bandHeat X θ (cutFamily b n) ω s = (1/2:ℝ) • (fun i =>
        Gaussian.pair (X s.toNNReal ω) (deriv (deriv (cutFamily b n i)))) := by
      funext i
      rw [bandHeat,indicator_of_mem hle,halfDrift,Gaussian.drift]
      rfl
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hh := (pairVector_bound (fun i => deriv (deriv (cutFamily b n i))) (X s.toNNReal ω) hC (hc n)).trans
      (mul_le_mul_of_nonneg_left hmass hC)
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
  · have he : bandHeat X θ (cutFamily b n) ω s = 0 := by
      funext i
      rw [bandHeat,indicator_of_notMem hle]
      rfl
    rw [he,norm_zero]
    positivity

theorem cutHeat_family_tendsto {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (ω : Ω) (s : ℝ) :
    Tendsto (fun n => bandHeat X θ (cutFamily b n) ω s) atTop
      (𝓝 (bandHeat X θ b ω s)) := by
  by_cases hle : s ≤ (θ ω:ℝ)
  · have he (n : ℕ) : bandHeat X θ (cutFamily b n) ω s =
        (1/2:ℝ) • (fun i => Gaussian.pair (X s.toNNReal ω) (deriv (deriv (cutFamily b n i)))) := by
      funext i
      rw [bandHeat,indicator_of_mem hle,halfDrift,Gaussian.drift]
      rfl
    have he' : bandHeat X θ b ω s = (1/2:ℝ) • (fun i => Gaussian.pair (X s.toNNReal ω) (deriv (deriv (b i)))) := by
      funext i
      rw [bandHeat,indicator_of_mem hle,halfDrift,Gaussian.drift]
      rfl
    simp_rw [he,he']
    exact tendsto_const_nhds.smul (pairVector_cut_tendsto hb (X s.toNNReal ω)).2
  · have he (c : ι → ℝ → ℝ) : bandHeat X θ c ω s = 0 := by
      funext i
      rw [bandHeat,indicator_of_notMem hle]
      rfl
    simp_rw [he]
    exact tendsto_const_nhds

theorem pastVector_cut_tendsto {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (ω : Ω) (p : Point) :
    Tendsto (fun n => pastVector X (cutFamily b n) ω p) atTop (𝓝 (pastVector X b ω p)) :=
  (pairVector_cut_tendsto hb (Function.leftLim (fun s => X s ω) p.1)).1

set_option maxHeartbeats 600000 in
theorem uncut_heat_mean (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    (hb : ∀ i, BoundedTest (b i)) (h : BoundedDerivatives φ M)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap)
    (hInt : ∀ n, Integrable (fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X (cutFamily b n) ω (s.toNNReal,0,0))
        (bandHeat X θ (cutFamily b n) ω s)) P) :
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X (cutFamily b n) ω (s.toNNReal,0,0))
        (bandHeat X θ (cutFamily b n) ω s)
    Integrable H P ∧ Tendsto (fun n => ∫ ω, Hn n ω ∂P) atTop (𝓝 (∫ ω, H ω ∂P)) := by
  classical
  intro H Hn
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  obtain ⟨C,hC,_,hc⟩ := cutFamily_bounds hb
  have hM := (norm_nonneg _).trans (h.first 0)
  let B := (1/2:ℝ)*C*(cap:ℝ)
  have hB := cutHeat_family_bound hb hC (fun n i y => (hc n i y).2) cap hcap
  let A := M*B*ν.real univ
  choose V hV hVe using fun n i => halfDrift_joint_ae S (cutApprox_test (hb i) n)
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => Hn n ω) atTop (𝓝 (H ω)) ∧ ∀ n, ‖Hn n ω‖ ≤ A := by
    filter_upwards [S.paths.cadlag,ae_all_iff.mpr fun n => ae_all_iff.mpr (hVe n)] with ω hx hv
    let L := fun n (s : ℝ) => pastVector X (cutFamily b n) ω (s.toNNReal,0,0)
    let G := fun n (s : ℝ) => bandHeat X θ (cutFamily b n) ω s
    let Z := fun s : ℝ => fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    let Zn := fun n s => fderiv ℝ φ (L n s) (G n s)
    have hG (n : ℕ) : Measurable (G n) := by
      apply Measurable.of_eval
      intro i
      change Measurable ((Iic (θ ω : ℝ)).indicator (halfDrift X (cutFamily b n i) ω))
      apply Measurable.indicator _ measurableSet_Iic
      have he : halfDrift X (cutFamily b n i) ω = fun s => V n i (ω,s) :=
        funext fun s => (hv n i s).symm
      rw [he]
      exact (hV n i).comp measurable_prodMk_left
    have hL (n : ℕ) : Measurable (L n) := by
      apply Measurable.of_eval
      intro i
      exact (beforeMark_meas hx (cutApprox_test (hb i) n)).comp
        ((measurable_real_toNNReal).prodMk measurable_const)
    have hZm (n) : Measurable (Zn n) := by
      have hr := (h.smooth.continuous.measurable.comp ((hL n).add (hG n))).sub (h.smooth.continuous.measurable.comp (hL n))
      have he := vectorError_meas (vectorError_cont h) (hL n) (hG n)
      change Measurable (fun s : ℝ => fderiv ℝ φ (L n s) (G n s))
      convert hr.sub he using 1
      funext s
      simp only [vectorError,Pi.sub_apply,Function.comp_apply,Pi.add_apply]
      ring
    have hNorm (n) : ∀ᵐ s ∂ν, ‖Zn n s‖ ≤ M*B := by
      filter_upwards [hB ω] with s hs
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h.first _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hs n) hM)
    have hlim : ∀ᵐ s ∂ν, Tendsto (fun n => Zn n s) atTop (𝓝 (Z s)) := by
      apply ae_of_all _
      intro s
      have hLc := pastVector_cut_tendsto (X:=X) hb ω (s.toNNReal,0,0)
      have hGc := cutHeat_family_tendsto (X:=X) (θ:=θ) hb ω s
      have hc : Continuous (Function.uncurry (fun x y : ι → ℝ => fderiv ℝ φ x y)) :=
        ((h.smooth.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
      exact vectorError_tendsto hc hLc hGc
    have hCon := tendsto_integral_of_dominated_convergence (fun _ => M*B)
      (fun n => (hZm n).aestronglyMeasurable) (integrable_const _) hNorm hlim
    constructor
    · simpa only [H,Hn,intervalIntegral.integral_of_le (NNReal.coe_nonneg T),ν,Z,Zn,L,G] using hCon
    · intro n
      change ‖∫ s in (0:ℝ)..(T:ℝ), Zn n s‖ ≤ A
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
      exact norm_integral_le_of_norm_le_const (hNorm n)
  have hHm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable)
    (hS.mono fun _ hw => hw.1)
  have hHb : ∀ᵐ ω ∂P, ‖H ω‖ ≤ A := by
    filter_upwards [hS] with ω hw
    exact le_of_tendsto hw.1.norm (.of_forall hw.2)
  have hHi : Integrable H P := (integrable_const A).mono' hHm hHb
  exact ⟨hHi,tendsto_integral_of_dominated_convergence (fun _ => A) (fun n => (hInt n).aestronglyMeasurable)
    (integrable_const _) (fun n => hS.mono fun _ hw => hw.2 n) (hS.mono fun _ hw => hw.1)⟩

#print axioms cutHeat_family_bound
#print axioms cutHeat_family_tendsto
#print axioms pastVector_cut_tendsto
#print axioms uncut_heat_mean

set_option maxHeartbeats 600000 in
theorem uncut_jump_mean (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    (hb : ∀ i, BoundedTest (b i)) (h : BoundedDerivatives φ M)
    (hEnv : ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ ω,
      spent a (fun z => markField γ u (fun _ => C) z.1 z.2) ω (θ ω) ≤ B)
    (hInt : ∀ n, Integrable (markBill (fun _ => intensity a) θ (markError X γ u (cutFamily b n) φ)) P) :
    let J := markBill (fun _ => intensity a) θ (markError X γ u b φ)
    let Jn := fun n => markBill (fun _ => intensity a) θ (markError X γ u (cutFamily b n) φ)
    Integrable J P ∧ Tendsto (fun n => ∫ ω, Jn n ω ∂P) atTop (𝓝 (∫ ω, J ω ∂P)) := by
  classical
  intro J Jn
  obtain ⟨C,hC,_,hc⟩ := cutFamily_bounds hb
  obtain ⟨B,hB,hPaid⟩ := hEnv C hC
  let K := ENNReal.ofReal (2*M)
  have hK : K < ∞ := ENNReal.ofReal_lt_top
  let A := (K*B).toReal
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => Jn n ω) atTop (𝓝 (J ω)) ∧ ∀ n, ‖Jn n ω‖ ≤ A := by
    filter_upwards [S.paths.cadlag] with ω hx
    let ν := (intensity a).restrict (before (θ ω))
    let g := fun p : Point => markField γ u (fun _ => C) ω p
    let w := fun p => (2*M)*(Stable.cost (g p)).toReal
    let Yn := fun n => markError X γ u (cutFamily b n) φ ω
    let Y := markError X γ u b φ ω
    have hg := markField_measurable S.paths.predictable γ (f := fun _ => C) measurable_const ω
    have hcost : (∫⁻ p, Stable.cost (g p) ∂ν) ≤ B := hPaid ω
    have hw : Integrable w ν :=
      (integrable_toReal_of_lintegral_ne_top (cost_cont.measurable.comp hg).aemeasurable
        (ne_top_of_le_ne_top hB.ne hcost)).const_mul _
    have hYm (n : ℕ) : Measurable (Yn n) := by
      have hL : Measurable (pastVector X (cutFamily b n) ω) :=
        Measurable.of_eval fun i => beforeMark_meas hx (cutApprox_test (hb i) n)
      have hG : Measurable (fun p => markVector γ u (cutFamily b n) (ω,p)) :=
        Measurable.of_eval fun i => markField_measurable S.paths.predictable γ
          ((cutApprox_test (hb i) n).1.continuous.measurable) ω
      exact vectorError_meas (vectorError_cont h) hL hG
    have hYbound (n : ℕ) (p : Point) : ‖Yn n p‖ ≤ w p :=
      vectorError_dom h _ _ (markVector_env_bound hC (fun i y => (hc n i y).1) ω p)
    have hLim : ∀ᵐ p ∂ν, Tendsto (fun n => Yn n p) atTop (𝓝 (Y p)) :=
      ae_of_all _ fun p => vectorError_tendsto (vectorError_cont h)
        (pastVector_cut_tendsto hb ω p) (markVector_cut_tendsto (u:=u) (γ:=γ) (b:=b) ω p)
    have hCon := tendsto_integral_of_dominated_convergence w
      (fun n => (hYm n).aestronglyMeasurable) hw (fun n => ae_of_all _ (hYbound n)) hLim
    constructor
    · exact hCon
    · intro n
      have hh : ‖Jn n ω‖ₑ ≤ K*B := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine le_trans ?_ (mul_le_mul_right hcost K)
        rw [← lintegral_const_mul' _ _ hK.ne]
        apply lintegral_mono
        intro p
        exact vectorError_eBound h _ _ (markVector_env_bound hC (fun i y => (hc n i y).1) ω p)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono (ENNReal.mul_lt_top hK hB).ne hh
  have hJm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable)
    (hS.mono fun _ hw => hw.1)
  have hJb : ∀ᵐ ω ∂P, ‖J ω‖ ≤ A := by
    filter_upwards [hS] with ω hw
    exact le_of_tendsto hw.1.norm (.of_forall hw.2)
  refine ⟨(integrable_const A).mono' hJm hJb,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => A) (fun n => (hInt n).aestronglyMeasurable)
    (integrable_const _) (fun n => hS.mono fun _ hw => hw.2 n) (hS.mono fun _ hw => hw.1)

#print axioms uncut_jump_mean

theorem stable_shapeStop_uncut_nonlinear_mean (S : LocalSolution D γ μ X u)
    {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (A : ℝ) (hA : 0 < A)
    (cap : ℕ) (T t : ℝ≥0) (h : BoundedDerivatives φ M) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let J := markBill (fun _ => intensity a) θ (markError X γ u b φ)
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    Integrable Y P ∧ Integrable J P ∧ Integrable H P ∧
      (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro σ θ v Y J H
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,endTime_eq ht]
    exact hs ω
  let vn := fun n => φ (fun i => Gaussian.pair μ (cutFamily b n i))
  let Yn := fun n ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (cutFamily b n i))
  let Jn := fun n => markBill (fun _ => intensity a) θ (markError X γ u (cutFamily b n) φ)
  let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
    fderiv ℝ φ (pastVector X (cutFamily b n) ω (s.toNNReal,0,0)) (bandHeat X θ (cutFamily b n) ω s)
  have hFinite (n) : Integrable (Yn n) P ∧ Integrable (Jn n) P ∧ Integrable (Hn n) P ∧
      (∫ ω, Yn n ω ∂P) = vn n + (∫ ω, Hn n ω ∂P) + ∫ ω, Jn n ω ∂P :=
    stable_shapeStop_nonlinear_mean S (fun i => cutApprox_test (hb i) n) A hA cap T t h
  have hEnv (C : ℝ) (hC : 0 ≤ C) : ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ ω,
      spent a (fun z => markField γ u (fun _ => C) z.1 z.2) ω (θ ω) ≤ B :=
    envelope_paid S C hC A cap T t
  have hMass : Integrable (fun ω => ((X (θ ω) ω).mass:ℝ)) P :=
    stable_shapeStop_totalMass_integrable S A hA cap T t
  obtain ⟨hY,hYlim⟩ := uncut_terminal_mean hb h hMass (fun n => (hFinite n).1)
  obtain ⟨hJ,hJlim⟩ := uncut_jump_mean S hb h hEnv (fun n => (hFinite n).2.1)
  obtain ⟨hH,hHlim⟩ := uncut_heat_mean S hb h cap hcap (fun n => (hFinite n).2.2.1)
  have hv : Tendsto vn atTop (𝓝 v) := (h.smooth.continuous.tendsto _).comp (pairVector_cut_tendsto hb μ).1
  have hR : Tendsto (fun n => vn n + (∫ ω, Hn n ω ∂P) + ∫ ω, Jn n ω ∂P) atTop
      (𝓝 (v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P)) :=
    (hv.add hHlim).add hJlim
  exact ⟨hY,hJ,hH,tendsto_nhds_unique hYlim (hR.congr' (.of_forall fun n => (hFinite n).2.2.2.symm))⟩

#print axioms stable_shapeStop_uncut_nonlinear_mean

theorem cost_small {r : ℝ} (hr : 0 ≤ r) (h₁ : r ≤ 1) :
    (Stable.cost r).toReal = r^2 := by
  unfold Stable.cost
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hr,← ENNReal.ofReal_pow hr]
  rw [min_eq_left (ENNReal.ofReal_le_ofReal (by nlinarith)),ENNReal.toReal_ofReal (sq_nonneg _)]

theorem cost_large {r : ℝ} (hr : 1 ≤ r) :
    (Stable.cost r).toReal = r := by
  have hr₀ := zero_le_one.trans hr
  unfold Stable.cost
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hr₀,← ENNReal.ofReal_pow hr₀]
  rw [min_eq_right (ENNReal.ofReal_le_ofReal (by nlinarith)),ENNReal.toReal_ofReal hr₀]

theorem cost_le_square (r : ℝ) (hr : 0 ≤ r) :
    (Stable.cost r).toReal ≤ r^2 := by
  have h : Stable.cost r ≤ ENNReal.ofReal (r^2) := by
    unfold Stable.cost
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hr,← ENNReal.ofReal_pow hr]
    exact min_le_left _ _
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h

theorem vectorCut_error_dom (hφ : ContDiff ℝ 2 φ) (B L C : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R ≥ B+L+2, ∀ hR : 0 < R,
      ∀ (y z : ι → ℝ) (r : ℝ), ‖y‖ ≤ B → 0 ≤ r → ‖z‖ ≤ L*r →
      |φ y| ≤ C → |φ (y+z)| ≤ C*(1+r) →
      ‖vectorError (vectorCut φ R hR) y z‖ ≤ K * (Stable.cost r).toReal := by
  let R₀ := B+L+2
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨D,hD⟩ := vectorCut_bounded hφ R₀ hR₀
  have hD₀ := (norm_nonneg _).trans (hD.first 0)
  let K := 2*D*L^2 + (3*C+D*L)
  have hK : 0 ≤ K := by positivity
  refine ⟨K,hK,?_⟩
  intro R hRbig hR y z r hy hr hz hφy hφz
  have hY₀ : ‖y‖ < R₀ := by dsimp [R₀]; linarith
  have hY : ‖y‖ < R := hY₀.trans_le hRbig
  have hCutY := vectorCut_jets (φ := φ) R hR hY
  have hCutY₀ := vectorCut_jets (φ := φ) R₀ hR₀ hY₀
  by_cases hsmall : r ≤ 1
  · have hZ₀ : ‖y+z‖ < R₀ := by
      have hZ := norm_add_le y z
      have hz' : ‖z‖ ≤ L := hz.trans (mul_le_of_le_one_right hL hsmall)
      dsimp [R₀]
      linarith
    have hZ : ‖y+z‖ < R := hZ₀.trans_le hRbig
    have he : vectorError (vectorCut φ R hR) y z = vectorError (vectorCut φ R₀ hR₀) y z := by
      simp only [vectorError,(vectorCut_jets (φ := φ) R hR hZ).1,
        (vectorCut_jets (φ := φ) R₀ hR₀ hZ₀).1,hCutY.1,hCutY₀.1,hCutY.2.1,hCutY₀.2.1]
    rw [he,cost_small hr hsmall]
    have hh := (vectorError_bound hD y z).trans
      (mul_le_mul_of_nonneg_left (cost_le_square _ (norm_nonneg _)) (by positivity : 0 ≤ 2*D))
    have hsq : ‖z‖^2 ≤ (L*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hz _
    exact hh.trans ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*D)).trans
      (by dsimp [K]; rw [mul_pow]; nlinarith [mul_nonneg (show 0 ≤ 3*C+D*L by positivity) (sq_nonneg r)]))
  · have hlarge : 1 ≤ r := le_of_not_ge hsmall
    rw [cost_large hlarge]
    have hDer : ‖fderiv ℝ (vectorCut φ R hR) y‖ ≤ D := by
      rw [hCutY.2.1,← hCutY₀.2.1]
      exact hD.first y
    have hd : ‖fderiv ℝ (vectorCut φ R hR) y z‖ ≤ D*(L*r) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDer (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hz hD₀)
    have hRawY := (vectorCut_abs (φ := φ) R hR y).trans hφy
    have hRawZ := (vectorCut_abs (φ := φ) R hR (y+z)).trans hφz
    calc
      ‖vectorError (vectorCut φ R hR) y z‖ ≤
          ‖vectorCut φ R hR (y+z) - vectorCut φ R hR y‖ + ‖fderiv ℝ (vectorCut φ R hR) y z‖ :=
        norm_sub_le _ _
      _ ≤ (‖vectorCut φ R hR (y+z)‖ + ‖vectorCut φ R hR y‖) + ‖fderiv ℝ (vectorCut φ R hR) y z‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ ≤ C*(1+r)+C + D*(L*r) := add_le_add
        (add_le_add (by simpa only [Real.norm_eq_abs] using hRawZ) (by simpa only [Real.norm_eq_abs] using hRawY)) hd
      _ ≤ K*r := by
        dsimp only [K]
        nlinarith [mul_nonneg hC (sub_nonneg.mpr hlarge),mul_nonneg (show 0 ≤ 2*D*L^2 by positivity) hr]

#print axioms cost_small
#print axioms cost_large
#print axioms cost_le_square
#print axioms vectorCut_error_dom

def addFiniteAtom (ν : FiniteMeasure ℝ) (r y : ℝ) : FiniteMeasure ℝ := by
  letI : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac y : Measure ℝ) := ⟨by simp⟩
  exact ⟨(ν : Measure ℝ) + ENNReal.ofReal r • Measure.dirac y,inferInstance⟩

theorem addFiniteAtom_pair (ν : FiniteMeasure ℝ) {f : ℝ → ℝ} (hf : Integrable f (ν : Measure ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    Gaussian.pair (addFiniteAtom ν r y) f = Gaussian.pair ν f + r*f y := by
  have hi : Integrable f (ENNReal.ofReal r • Measure.dirac y : Measure ℝ) :=
    (integrable_dirac (f := f) (a := y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold Gaussian.pair
  change (∫ z, f z ∂((ν:Measure ℝ)+ENNReal.ofReal r • Measure.dirac y)) = _
  rw [integral_add_measure hf hi,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hr]
  rfl

theorem addFiniteAtom_mass (ν : FiniteMeasure ℝ) {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    ((addFiniteAtom ν r y).mass:ℝ) = (ν.mass:ℝ)+r := by
  have he := addFiniteAtom_pair ν (f := fun _ => (1:ℝ)) (integrable_const _) hr y
  have hm (η : FiniteMeasure ℝ) : Gaussian.pair η (fun _ => 1) = (η.mass:ℝ) := by
    unfold Gaussian.pair
    rw [integral_const,smul_eq_mul,mul_one,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [hm,hm,mul_one] at he
  exact he

theorem past_mark_addAtom {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (ω : Ω) (p : Point) :
    let η := Function.leftLim (fun s => X s ω) p.1
    let r := markField γ u (fun _ => (1:ℝ)) ω p
    pastVector X b ω p + markVector γ u b (ω,p) =
      fun i => Gaussian.pair (addFiniteAtom η r p.2.1) (b i) := by
  intro η r
  have hr : 0 ≤ r := by unfold r markField; positivity
  funext i
  obtain ⟨C,hC,hb'⟩ := (hb i).bounds
  have hi : Integrable (b i) (η : Measure ℝ) :=
    Integrable.of_bound (hb i).smooth.continuous.measurable.aestronglyMeasurable C
      (ae_of_all _ fun x => (hb' x).1)
  rw [addFiniteAtom_pair η hi hr]
  unfold pastVector beforeMark markVector r markField η
  simp only [Pi.add_apply]
  ring

theorem actual_pre_mass_bound (S : LocalSolution D γ μ X u)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun s => X s ω) T cap) :
    ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → p.1 ≤ θ ω →
      ((Function.leftLim (fun s => X s ω) p.1).mass:ℝ) ≤ cap := by
  filter_upwards [S.paths.cadlag] with ω hw p hp hle
  exact Clock.left_mass_le hw hp (hle.trans (hcap ω))

theorem pastVector_norm_bound (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ i y, ‖b i y‖ ≤ L)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun s => X s ω) T cap) :
    ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → p.1 ≤ θ ω →
      ‖pastVector X b ω p‖ ≤ L*(cap:ℝ) := by
  filter_upwards [actual_pre_mass_bound S cap hcap] with ω hw p hp ht
  exact (pairVector_bound b (Function.leftLim (fun s => X s ω) p.1) hL hb).trans
    (mul_le_mul_of_nonneg_left (hw p hp ht) hL)

#print axioms addFiniteAtom_pair
#print axioms addFiniteAtom_mass
#print axioms past_mark_addAtom
#print axioms actual_pre_mass_bound
#print axioms pastVector_norm_bound

def vectorCutSeq (φ : (ι → ℝ) → ℝ) (R : ℝ) (hR : 0 < R) (n : ℕ) : (ι → ℝ) → ℝ :=
  vectorCut φ (R+(n:ℝ)) (hR.trans_le (le_add_of_nonneg_right (by positivity)))

theorem vectorCutSeq_eventually (φ : (ι → ℝ) → ℝ) (R : ℝ) (hR : 0 < R) (x : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, vectorCutSeq φ R hR n x = φ x ∧
      fderiv ℝ (vectorCutSeq φ R hR n) x = fderiv ℝ φ x := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : ‖x‖ < R+(n:ℝ) := (hN.trans_le (Nat.cast_le.mpr hn)).trans_le (by linarith)
  exact ⟨(vectorCut_jets (φ:=φ) _ _ hx).1,(vectorCut_jets (φ:=φ) _ _ hx).2.1⟩

theorem growth_terminal_mean {b : ι → ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ ν : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ν (b i))| ≤ C*(1+(ν.mass:ℝ)))
    (hMass : Integrable (fun ω => ((X (θ ω) ω).mass:ℝ)) P)
    (hInt : ∀ n, Integrable (fun ω => vectorCutSeq φ R hR n (fun i => Gaussian.pair (X (θ ω) ω) (b i))) P) :
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let Yn := fun n ω => vectorCutSeq φ R hR n (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    Integrable Y P ∧ Tendsto (fun n => ∫ ω, Yn n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  intro Y Yn
  let B := fun ω => C*(1+((X (θ ω) ω).mass:ℝ))
  have hB : Integrable B P := ((integrable_const (1:ℝ)).add hMass).const_mul C
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)) := ae_of_all _ fun ω =>
    tendsto_const_nhds.congr' ((vectorCutSeq_eventually φ R hR (fun i => Gaussian.pair (X (θ ω) ω) (b i))).mono
      fun _ he => he.1.symm)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable) hlim
  have hDom (n) (ω) : ‖Yn n ω‖ ≤ B ω := (Real.norm_eq_abs _).trans_le
    ((vectorCut_abs (φ := φ) (R+(n:ℝ)) _ _).trans (hGrowth (X (θ ω) ω)))
  refine ⟨hB.mono' hm (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hGrowth (X (θ ω) ω))),?_⟩
  exact tendsto_integral_of_dominated_convergence B (fun n => (hInt n).aestronglyMeasurable)
    hB (fun n => ae_of_all _ (hDom n)) hlim

theorem growth_heat_fixed (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ i y, ‖b i y‖ ≤ L)
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun s => X s ω) T cap)
    {R : ℝ} (hR : 0 < R) (hRbig : L*(cap:ℝ) < R) :
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ (vectorCutSeq φ R hR n) (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    ∀ n, Hn n =ᵐ[P] H := by
  intro H Hn n
  filter_upwards [pastVector_norm_bound S hL hb cap hcap] with ω hw
  dsimp only [H,Hn]
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases hle : s ≤ (θ ω:ℝ)
  · have hpre := hw (s.toNNReal,0,0) (Real.toNNReal_pos.mpr hs.1) (Real.toNNReal_le_iff_le_coe.mpr hle)
    have hpre' : ‖pastVector X b ω (s.toNNReal,0,0)‖ < R+(n:ℝ) :=
      (hpre.trans_lt hRbig).trans_le (by linarith [show 0 ≤ (n:ℝ) by positivity])
    unfold vectorCutSeq
    rw [(vectorCut_jets (φ := φ) _ _ hpre').2.1]
  · have hz : bandHeat X θ b ω s = 0 := by
      funext i
      rw [bandHeat,indicator_of_notMem hle]
      rfl
    rw [hz,map_zero,map_zero]

#print axioms vectorCutSeq_eventually
#print axioms growth_terminal_mean
#print axioms growth_heat_fixed

theorem pastVector_meas_uncut {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i))
    (ω : Ω) (hx : IsCadlag (fun t => X t ω)) : Measurable (pastVector X b ω) := by
  have hm (n : ℕ) : Measurable (pastVector X (cutFamily b n) ω) :=
    Measurable.of_eval fun i => beforeMark_meas hx (cutApprox_test (hb i) n)
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr (pastVector_cut_tendsto hb ω))

theorem markVector_meas_uncut (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    (hb : ∀ i, BoundedTest (b i)) (ω : Ω) :
    Measurable (fun p => markVector γ u b (ω,p)) :=
  Measurable.of_eval fun i => markField_measurable S.paths.predictable γ (hb i).smooth.continuous.measurable ω

theorem markError_vectorCut_eventually {b : ι → ℝ → ℝ} (R : ℝ) (hR : 0 < R)
    (ω : Ω) (p : Point) :
    ∀ᶠ n : ℕ in atTop,
      markError X γ u b (vectorCutSeq φ R hR n) ω p = markError X γ u b φ ω p := by
  filter_upwards [vectorCutSeq_eventually φ R hR (pastVector X b ω p),
    vectorCutSeq_eventually φ R hR (pastVector X b ω p + markVector γ u b (ω,p))] with n hY hZ
  simp only [markError,vectorError,hY.1,hY.2,hZ.1]

theorem growth_cut_jump_dom (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    (hb : ∀ i, BoundedTest (b i)) (hφ : ContDiff ℝ 2 φ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hBound : ∀ i y, ‖b i y‖ ≤ L)
    (hGrowth : ∀ ν : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ν (b i))| ≤ C*(1+(ν.mass:ℝ)))
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun s => X s ω) T cap)
    {R : ℝ} (hR : 0 < R) (hRbig : L*(cap:ℝ)+L+2 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → p.1 ≤ θ ω → ∀ n,
      ‖markError X γ u b (vectorCutSeq φ R hR n) ω p‖ ≤
      K*(Stable.cost (markField γ u (fun _ => (1:ℝ)) ω p)).toReal := by
  let C₀ := C*(1+(cap:ℝ))
  have hC₀ : 0 ≤ C₀ := by positivity
  obtain ⟨K,hK,hKD⟩ := vectorCut_error_dom hφ (L*(cap:ℝ)) L C₀ (by positivity) hL hC₀
  refine ⟨K,hK,?_⟩
  filter_upwards [actual_pre_mass_bound S cap hcap,pastVector_norm_bound S hL hBound cap hcap]
    with ω hmass hnorm p hp hle n
  let η := Function.leftLim (fun s => X s ω) p.1
  let y := pastVector X b ω p
  let z := markVector γ u b (ω,p)
  let r := markField γ u (fun _ => (1:ℝ)) ω p
  have hr : 0 ≤ r := by unfold r markField; positivity
  have hz : ‖z‖ ≤ L*r := by
    have hz := markVector_env_bound (u:=u) (γ:=γ) hL hBound ω p
    change ‖z‖ ≤ markField γ u (fun _ => L) ω p at hz
    refine hz.trans_eq ?_
    unfold r markField
    ring
  have hyG : |φ y| ≤ C₀ := (hGrowth η).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hmass p hp hle) 1) hC)
  have hzG : |φ (y+z)| ≤ C₀*(1+r) := by
    have he := past_mark_addAtom (γ:=γ) (X:=X) (u:=u) hb ω p
    change y+z = fun i => Gaussian.pair (addFiniteAtom η r p.2.1) (b i) at he
    rw [he]
    refine (hGrowth _).trans ?_
    rw [addFiniteAtom_mass η hr]
    have hm := hmass p hp hle
    dsimp only [C₀]
    nlinarith [mul_nonneg hC hr,mul_nonneg (show 0 ≤ C*(cap:ℝ) by positivity) hr,
      mul_nonneg hC (sub_nonneg.mpr hm)]
  change ‖vectorError (vectorCutSeq φ R hR n) y z‖ ≤ _
  exact hKD (R+(n:ℝ)) (hRbig.trans (le_add_of_nonneg_right (by positivity))) _ y z r
    (hnorm p hp hle) hr hz hyG hzG

set_option maxHeartbeats 700000 in
theorem growth_jump_mean (S : LocalSolution D γ μ X u) {b : ι → ℝ → ℝ}
    (hb : ∀ i, BoundedTest (b i)) (hφ : ContDiff ℝ 2 φ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hBound : ∀ i y, ‖b i y‖ ≤ L)
    (hGrowth : ∀ ν : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ν (b i))| ≤ C*(1+(ν.mass:ℝ)))
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun s => X s ω) T cap)
    {R : ℝ} (hR : 0 < R) (hRbig : L*(cap:ℝ)+L+2 ≤ R)
    {B : ℝ≥0∞} (hB : B < ∞)
    (hPaid : ∀ ω, spent a (fun z => markField γ u (fun _ => (1:ℝ)) z.1 z.2) ω (θ ω) ≤ B)
    (hInt : ∀ n, Integrable (markBill (fun _ => intensity a) θ (markError X γ u b (vectorCutSeq φ R hR n))) P) :
    let J := markBill (fun _ => intensity a) θ (markError X γ u b φ)
    let Jn := fun n => markBill (fun _ => intensity a) θ (markError X γ u b (vectorCutSeq φ R hR n))
    Integrable J P ∧ Tendsto (fun n => ∫ ω, Jn n ω ∂P) atTop (𝓝 (∫ ω, J ω ∂P)) := by
  classical
  intro J Jn
  obtain ⟨K,hK,hDom⟩ := growth_cut_jump_dom S hb hφ hL hC hBound hGrowth cap hcap hR hRbig
  let A := (ENNReal.ofReal K * B).toReal
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => Jn n ω) atTop (𝓝 (J ω)) ∧ ∀ n, ‖Jn n ω‖ ≤ A := by
    filter_upwards [S.paths.cadlag,hDom] with ω hx hd
    let ν := (intensity a).restrict (before (θ ω))
    let r := fun p : Point => markField γ u (fun _ => (1:ℝ)) ω p
    let w := fun p => K*(Stable.cost (r p)).toReal
    let Yn := fun n => markError X γ u b (vectorCutSeq φ R hR n) ω
    let Y := markError X γ u b φ ω
    have hr := markField_measurable S.paths.predictable γ (f:=fun _ => (1:ℝ)) measurable_const ω
    have hcost : (∫⁻ p, Stable.cost (r p) ∂ν) ≤ B := hPaid ω
    have hw : Integrable w ν := (integrable_toReal_of_lintegral_ne_top
      (cost_cont.measurable.comp hr).aemeasurable (ne_top_of_le_ne_top hB.ne hcost)).const_mul _
    have hLmeas := pastVector_meas_uncut hb ω hx
    have hGmeas := markVector_meas_uncut S hb ω
    have hYm (n) : Measurable (Yn n) := by
      obtain ⟨C,hC⟩ := vectorCut_bounded hφ (R+(n:ℝ)) (hR.trans_le (le_add_of_nonneg_right (by positivity)))
      exact vectorError_meas (vectorError_cont hC) hLmeas hGmeas
    have hYbound (n) : ∀ᵐ p ∂ν, ‖Yn n p‖ ≤ w p := by
      filter_upwards [ae_restrict_mem (before_meas _),ae_restrict_of_ae (no_fixed_time a 0)] with p hle hp
      exact hd p (lt_of_le_of_ne bot_le hp.symm) hle n
    have hlim : ∀ᵐ p ∂ν, Tendsto (fun n => Yn n p) atTop (𝓝 (Y p)) :=
      ae_of_all _ fun p => tendsto_const_nhds.congr' ((markError_vectorCut_eventually (φ := φ) (b:=b) R hR ω p).mono fun n h => h.symm)
    have hCon := tendsto_integral_of_dominated_convergence w
      (fun n => (hYm n).aestronglyMeasurable) hw hYbound hlim
    constructor
    · exact hCon
    · intro n
      have hh : ‖Jn n ω‖ₑ ≤ ENNReal.ofReal K * B := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine le_trans ?_ (mul_le_mul_right hcost _)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [hYbound n] with p hp
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hp).trans_eq ?_
        dsimp only [w]
        rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal (cost_finite _)]
      simpa only [toReal_eNorm] using ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB).ne hh
  have hJm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable)
    (hS.mono fun _ hw => hw.1)
  have hJb : ∀ᵐ ω ∂P, ‖J ω‖ ≤ A := by
    filter_upwards [hS] with ω hw
    exact le_of_tendsto hw.1.norm (.of_forall hw.2)
  exact ⟨(integrable_const A).mono' hJm hJb,tendsto_integral_of_dominated_convergence
    (fun _ => A) (fun n => (hInt n).aestronglyMeasurable) (integrable_const _)
    (fun n => hS.mono fun _ hw => hw.2 n) (hS.mono fun _ hw => hw.1)⟩

#print axioms pastVector_meas_uncut
#print axioms markVector_meas_uncut
#print axioms markError_vectorCut_eventually
#print axioms growth_cut_jump_dom
#print axioms growth_jump_mean

theorem stable_shapeStop_growth_nonlinear_mean (S : LocalSolution D γ μ X u)
    {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i)) (A : ℝ) (hA : 0 < A)
    (cap : ℕ) (T t : ℝ≥0) (hφ : ContDiff ℝ 2 φ)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ ν : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ν (b i))| ≤ C*(1+(ν.mass:ℝ))) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let J := markBill (fun _ => intensity a) θ (markError X γ u b φ)
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    Integrable Y P ∧ Integrable J P ∧ Integrable H P ∧
      (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro σ θ v Y J H
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,endTime_eq ht]
    exact hs ω
  obtain ⟨L,hL,hBound,_⟩ := cutFamily_bounds hb
  let R := L*(cap:ℝ)+L+2
  have hR : 0 < R := by positivity
  have hRbig : L*(cap:ℝ) < R := by dsimp [R]; linarith
  let ψ := vectorCutSeq φ R hR
  let vn := fun n => ψ n (fun i => Gaussian.pair μ (b i))
  let Yn := fun n ω => ψ n (fun i => Gaussian.pair (X (θ ω) ω) (b i))
  let Jn := fun n => markBill (fun _ => intensity a) θ (markError X γ u b (ψ n))
  let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
    fderiv ℝ (ψ n) (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
  have hFinite (n) : Integrable (Yn n) P ∧ Integrable (Jn n) P ∧ Integrable (Hn n) P ∧
      (∫ ω, Yn n ω ∂P) = vn n + (∫ ω, Hn n ω ∂P) + ∫ ω, Jn n ω ∂P := by
    obtain ⟨D,hD⟩ := vectorCut_bounded hφ (R+(n:ℝ)) (hR.trans_le (le_add_of_nonneg_right (by positivity)))
    exact stable_shapeStop_uncut_nonlinear_mean S hb A hA cap T t hD
  have hMass : Integrable (fun ω => ((X (θ ω) ω).mass:ℝ)) P :=
    stable_shapeStop_totalMass_integrable S A hA cap T t
  obtain ⟨hY,hYlim⟩ := growth_terminal_mean hR hC hGrowth hMass (fun n => (hFinite n).1)
  have hHeq : ∀ n, Hn n =ᵐ[P] H := growth_heat_fixed S hL (fun i y => (hBound i y).1) cap hcap hR hRbig
  have hH := ((hFinite 0).2.2.1).congr (hHeq 0)
  have hHlim : Tendsto (fun n => ∫ ω, Hn n ω ∂P) atTop (𝓝 (∫ ω, H ω ∂P)) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (integral_congr_ae (hHeq n)).symm)
  obtain ⟨B,hB,hPaid⟩ := envelope_paid S 1 zero_le_one A cap T t
  change ∀ ω, spent a (fun z => markField γ u (fun _ => (1:ℝ)) z.1 z.2) ω (θ ω) ≤ B at hPaid
  obtain ⟨hJ,hJlim⟩ := growth_jump_mean S hb hφ hL hC (fun i y => (hBound i y).1)
    hGrowth cap hcap hR le_rfl hB hPaid (fun n => (hFinite n).2.1)
  have hv : Tendsto vn atTop (𝓝 v) := tendsto_const_nhds.congr'
    ((vectorCutSeq_eventually φ R hR (fun i => Gaussian.pair μ (b i))).mono fun _ h => h.1.symm)
  have hLim : Tendsto (fun n => vn n + (∫ ω, Hn n ω ∂P) + ∫ ω, Jn n ω ∂P) atTop
      (𝓝 (v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P)) := (hv.add hHlim).add hJlim
  exact ⟨hY,hJ,hH,tendsto_nhds_unique hYlim (hLim.congr' (.of_forall fun n => (hFinite n).2.2.2.symm))⟩

#print axioms stable_shapeStop_growth_nonlinear_mean
end Unified.DotTakeover.ShapeCutoff
