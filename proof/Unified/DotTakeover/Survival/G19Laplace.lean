import Unified.DotTakeover.Survival.G19Slab

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

variable {d j k C : ℝ} {n : ℕ}

/-- All spatial readings are in the original coordinates. Only the
clock parameter and the heat mass are normalized. -/
def normalizedH (X : Paths.Process Ω) (A : Set ℝ) (t k : ℝ) (n : ℕ) (s : ℝ≥0) (w : Ω) :=
  slabRead X A t k n (s,w)

def LaplaceSlab (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (J : Set ℝ) (R t k d j C : ℝ) (n : ℕ) : Prop :=
  ∀ E : Set Ω, MeasurableSet[F (pastTime t n).toNNReal] E →
    ∃ K : ℝ, 0 ≤ K ∧ clockFactor d * K ≤ C ∧
    ∀ i : ℕ,
      let l := Unified.Local18.probe (barrier d j C n) i
      let A := stageSet J R t n
      let H := slabRead X A t k n
      let G := slabRead X (stageSet J R t (n+1)) t k n
      let S := (stepTime n / 2).toNNReal
      ∃ Q : ℝ≥0 → Ω → ℝ≥0∞,
        LaplaceTest (P.restrict E) (normalizedH X A t k n) Q S l (d+j) ∧
        ∀ᵐ w ∂P.restrict E,
          (∫⁻ u in timeSlab n, ENNReal.ofReal (poleCharge H G d j l (u,w))) ≤
            ENNReal.ofReal K * Q S w

set_option maxHeartbeats 1200000 in
theorem poles_of_laplace (h : ReadPaths P F X μ) (ht : 0 < t)
    (ne : J.Nonempty) (w : shortWidth J t) (hc : 0 < C)
    (source : LaplaceSlab P F X J R t k d j C n) :
    poleSlab P F X J R t k d j C n := by
  intro E me
  obtain ⟨K,hk,cost,src⟩ := source E me
  refine ⟨K,hk,cost,?_⟩
  intro i
  let l := Unified.Local18.probe (barrier d j C n) i
  let W := averageSpace P E n
  let A := stageSet J R t n
  let H := slabRead X A t k n
  let G := slabRead X (stageSet J R t (n+1)) t k n
  let Y := normalizedH X A t k n
  let S := (stepTime n / 2).toNNReal
  let f := poleCharge H G d j l
  let a := (t^(k+1/2))⁻¹
  have pa : 0 < a := by unfold a; positivity
  have pl : 0 < l := by
    have := barrier_pos hc d j
    unfold l Unified.Local18.probe barrier stepRatio
    positivity
  obtain ⟨Q,test,link⟩ := src i
  have init : Y 0 = fun ω => a * amount X J R t n ω := by
    funext ω
    simp only [Y,normalizedH,slabRead,sliceTime,NNReal.coe_zero,mul_zero,add_zero] <;> rfl
  have hi : Integrable (Y 0) (P.restrict E) := by
    rw [init]
    exact ((h.1.current _ _ (past_bounds ht n).1 (past_bounds ht n).2 A
      (stage_meas ..)).const_mul a).integrableOn
  have nn (s : ℝ≥0) (_ : s ≤ S) : 0 ≤ᵐ[P.restrict E] Y s :=
    ae_of_all _ fun _ => mul_nonneg pa.le (charge_nonneg _ _ _)
  have b := laplace_budget pl hi nn test
  have mf : AEMeasurable f W := by
    have mh : AEMeasurable H W := (slab_meas h ht (stage_fin ne w R n) E k n).aemeasurable
    have mg : AEMeasurable G W := (slab_meas h ht (stage_fin ne w R (n+1)) E k n).aemeasurable
    unfold f poleCharge excess
    exact ((aemeasurable_const.mul mh).neg.exp).mul
      (((mg.sub (aemeasurable_const.mul mh)).max aemeasurable_const).pow_const _)
  have nf : 0 ≤ᵐ[W] f := by
    refine ae_of_all _ fun z => ?_
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_max_right _ _) _)
  have out : (∫⁻ z, ENNReal.ofReal (f z) ∂W) ≤ ENNReal.ofReal
      (K * (∫ ω in E, Y 0 ω ∂P) * l^(1-(d+j))) := by
    dsimp only [W, averageSpace]
    rw [lintegral_prod_symm _ mf.ennreal_ofReal]
    refine (lintegral_mono_ae link).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right b _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hk,mul_assoc]
  have fi : Integrable f W := ⟨mf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal nf).mpr (out.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal fi nf] at out
  have pos := integral_nonneg_of_ae (nn 0 bot_le)
  have upper := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp out
  rw [init,integral_const_mul] at upper
  exact ⟨fi,upper⟩

def laplaceData (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (α γ R C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
    ∀ n, LaplaceSlab P F X J R t (Local17.Physical.powerIndex α γ) (α-α*γ) (α*γ) C n

theorem slabs_of_laplace {α γ : ℝ} (h : ReadPaths P F X μ) (hc : 0 < C)
    (data : laplaceData P F X α γ R C) : allSlabs P F X α γ R C :=
  fun t ht J ne ord w n => slab_of_poles h ht ne w
    (poles_of_laplace h ht ne w hc (data t ht J ne ord w n))

open Unified.Local17.Physical

theorem power_step_of_laplace [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {u : Paths.Field Ω} {K : Law}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hr : 4 ≤ R) (hc : 0 < C)
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (data : laplaceData P F X α γ R C) :
    let d := α-α*γ
    let j := α*γ
    (0 < barrierStart d j C ∧ 0 < 6*smallFee d ∧ 6*smallFee d < (2:ℝ)^(-1/d)) ∧
    ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
      ∀ n, StepConclusion P F X J R t (powerIndex α γ) d j C n :=
  power_step ha hg hr hc sol (slabs_of_laplace (power_paths sol) hc data)

theorem difference_of_laplace {i : Option Stable.Index} {γ : ℝ} {ν δ : FM}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hr : 4 ≤ R) (hc : 0 < C)
    (w : OrderedWeakPair.{v} i γ ν δ)
    (data : letI := w.m; laplaceData w.P w.F w.Z (orderedAlpha i) γ R C) :
    letI := w.m
    shortAndCompact w.P w.Z δ (powerIndex (orderedAlpha i) γ)
      (laplaceCost (orderedAlpha i-orderedAlpha i*γ) (orderedAlpha i*γ) C) R := by
  letI := w.m
  letI := w.pr
  exact both_of_short (difference_short hg hr hc w
    (slabs_of_laplace (difference_readings w) hc data)) (laplaceCost_pos hc _ _) hr

end SHEUnified.Group19
end

#check @SHEUnified.Group19.normalizedH
#print axioms SHEUnified.Group19.normalizedH
#check @SHEUnified.Group19.LaplaceSlab
#print axioms SHEUnified.Group19.LaplaceSlab
#check @SHEUnified.Group19.poles_of_laplace
#print axioms SHEUnified.Group19.poles_of_laplace
#check @SHEUnified.Group19.laplaceData
#print axioms SHEUnified.Group19.laplaceData
#check @SHEUnified.Group19.slabs_of_laplace
#print axioms SHEUnified.Group19.slabs_of_laplace
#check @SHEUnified.Group19.power_step_of_laplace
#print axioms SHEUnified.Group19.power_step_of_laplace
#check @SHEUnified.Group19.difference_of_laplace
#print axioms SHEUnified.Group19.difference_of_laplace
#check @Unified.Local18.LaplaceTest
#print axioms Unified.Local18.LaplaceTest
#check @Unified.Local18.laplace_budget
#print axioms Unified.Local18.laplace_budget
