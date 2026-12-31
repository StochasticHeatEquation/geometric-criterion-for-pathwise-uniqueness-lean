import Unified.DotTakeover.G04Laplace.G04FinalManuscriptR1
import Unified.L15Boundary.ScalarSplit
import Unified.ResolveIdentify
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open Unified.Theory01.PowerHeat
open G04.Dual G04.Dual.Grid
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.BoundaryFive
namespace CriticalWhite
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
local notation "FM" => FiniteMeasure ℝ

def dualRead (W : G04.Dual.Iterate.Family) (μ ν : FM) (t a : ℝ≥0) : ℝ :=
  Real.exp (-(∫ x, HeatStart.evolve ν a x ∂(NoJump.V W μ (t-a) ()).toMeasure))

theorem dualRead_bounds (W : G04.Dual.Iterate.Family) (μ ν : FM) (t a : ℝ≥0) :
    dualRead W μ ν t a ∈ Icc (0:ℝ) 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (integral_nonneg fun x => HeatStart.nonneg ν _ x))⟩

theorem dualRead_add (W : G04.Dual.Iterate.Family) (μ ν δ : FM) (t a : ℝ≥0)
    (ha : 0 < a) :
    dualRead W μ (ν+δ) t a = dualRead W μ ν t a * dualRead W μ δ t a := by
  have ha' : 0 < (a:ℝ) := NNReal.coe_pos.mpr ha
  have hAdd : HeatStart.evolve (ν+δ) a =
      HeatStart.evolve ν a + HeatStart.evolve δ a := by
    funext x
    exact integral_add_measure (HeatStart.slice_integrable ν ha' x)
      (HeatStart.slice_integrable δ ha' x)
  let P := (NoJump.V W μ (t-a) ()).toMeasure
  have hi (ρ : FM) : Integrable (HeatStart.evolve ρ a) P := by
    obtain ⟨hC,A,hA⟩ := Mild.evolve_bounded ρ ha'
    exact (integrable_const A).mono' hC.aestronglyMeasurable (ae_of_all _ hA)
  unfold dualRead
  rw [hAdd]
  simp only [Pi.add_apply]
  rw [integral_add (hi ν) (hi δ),neg_add,Real.exp_add]

theorem unit_alive {W : G04.Dual.Iterate.Family} {μ : FM}
    {f : ℝ → ℝ} {T : ℝ≥0} {L C : ℝ}
    (ho : Outcome NoJump.P NoJump.F f μ (NoJump.V W μ) (NoJump.density W μ 2 C T)
      (fun _ => ⊤) (fun _ => []) 2 (1/2) .linear 1 L C T)
    (he : (∫ y, f y)/L + Real.exp L/C < 1) :
    let σ := first (fun _ => ⊤) T 2 (NoJump.density W μ 2 C T) C
    aliveEvent σ T = univ ∧ NoJump.P.real {ζ | σ ζ ≤ T} = 0 := by
  intro σ
  have bound : NoJump.P.real {ζ | σ ζ ≤ T} < 1 := by
    refine lt_of_le_of_lt ?_ he
    simpa only [σ,Branch.symbol,inv_one,one_mul] using ho.exit
  have hn : ¬ σ () ≤ (T:WithTop ℝ≥0) := by
    intro h
    have e : {ζ : Unit | σ ζ ≤ (T:WithTop ℝ≥0)} = univ := by
      ext ζ
      cases ζ
      change (σ () ≤ (T:WithTop ℝ≥0)) ↔ True
      exact iff_true_intro h
    rw [e] at bound
    simp [NoJump.P,Measure.real] at bound
  have hA : aliveEvent σ T = univ := by
    ext ζ
    cases ζ
    change ((T:WithTop ℝ≥0) < σ ()) ↔ True
    exact iff_true_intro (lt_of_not_ge hn)
  have hD : {ζ : Unit | σ ζ ≤ (T:WithTop ℝ≥0)} = ∅ := by
    ext ζ
    cases ζ
    change (σ () ≤ (T:WithTop ℝ≥0)) ↔ False
    exact iff_false_intro hn
  refine ⟨hA,?_⟩
  change NoJump.P.real {ζ | σ ζ ≤ (T:WithTop ℝ≥0)} = 0
  rw [hD]
  simp [Measure.real]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : WhiteNoise P F} {ν : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- No cutoff error at the critical Gaussian index j=1. The actual fixed-lag
crossing proof has zero symbol defect. The Unit dual is genuinely alive
under the deterministic numerical budget. -/
theorem linear_read_error (hx : Gaussian.WeakSolution N (1/2) ν X u)
    {t a : ℝ≥0} (ht : 0 < t) (ha : 0 < a) (hat : a < t)
    (f : ℝ →ᵇ ℝ) (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f)
    (μ : FM) (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (W : G04.Dual.Iterate.Family) (hw : GlobalLaw 2 1 W)
    (L C : ℝ)
    (ho : Outcome NoJump.P NoJump.F f μ (NoJump.V W μ) (NoJump.density W μ 2 C (t-a))
      (fun _ => ⊤) (fun _ => []) 2 (1/2) .linear 1 L C (t-a))
    (hbudget : (∫ y, f y)/L + Real.exp L/C < 1) :
    |(∫ ω, Real.exp (-Gaussian.pair (X t ω) f) ∂P) - dualRead W μ ν t a| ≤
    ‖f‖ * (∫⁻ ω, SHEClosed.Actual.variation (X 0 ω) (X a ω) a ∂P).toReal := by
  letI : NoJump.F.IsComplete NoJump.P := NoJump.complete
  letI : NoJump.F.IsRightContinuous := NoJump.rc
  let T := t-a
  let V := NoJump.V W μ
  let v := NoJump.density W μ 2 C T
  let η : Unit → WithTop ℝ≥0 := fun _ => ⊤
  let J : Unit → List Hit := fun _ => []
  let σ := first η T 2 v C
  have hT : 0 < T := tsub_pos_of_lt hat
  have hTR : T < t := tsub_lt_self ht ha
  have hRT : t-T = (0:ℝ≥0)+a := by simp [T,tsub_tsub_cancel_of_le hat.le]
  have hRT' : (a:ℝ) ≤ ((t-T:ℝ≥0):ℝ) := by rw [hRT,zero_add]
  have he : EvolutionOn NoJump.P NoJump.F μ W 2 1 L C T V v η J .linear () :=
    ⟨rfl,rfl,rfl,rfl⟩
  have hw' : GlobalLaw 2 (Branch.linear.drift 1) W := hw
  have hq : Branch.linear.index < (3/2:ℝ) := by norm_num [Branch.index]
  have hqα : (3/2:ℝ) < 2 := by norm_num
  obtain ⟨K,hK,hm⟩ := gaussian_uniform_window_moments (R:=t) (q:=(3/2:ℝ)) hx ht (by norm_num)
  have hK' : 0 ≤ K*(1+(a:ℝ)^(-(3/2:ℝ)/2)*(ν.toMeasure.real univ)^(3/2:ℝ)) := by positivity
  have hi : Integrable f := f.continuous.integrable_of_hasCompactSupport hc
  have hB : MeasurableSet[F 0] (univ : Set Ω) := MeasurableSet.univ
  have hfix (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :=
    actual_gaussian_fixed_compare (Q:=NoJump.P) (G:=NoJump.F) (b:=.linear) (R:=t) (r:=0) (B:=univ) (h:=h) hx (show Driving NoJump.P NoJump.F .linear from ()) hw' he ho hT hTR
      bot_le hB hh hh1 hq hqα
  have hTV := SHEClosed.Actual.gaussian_shifted_variation_finite hx 0 ha
  have H := actual_comparison_from_fixed (B:=univ) (r:=0) (gaussian_actual_pathData hx)
    hf hi hs hμ ho hT hTR ha hRT MeasurableSet.univ hq hqα
    hK' (hm T a (NNReal.coe_pos.mpr ha) hRT') hTV hfix
  dsimp only at H
  rw [initial_expectation_real (P:=P) (B:=univ) _ hx.paths.adapted.measurable f hf,
    stateExpectation_real (P:=P) (Q:=NoJump.P) (B:=univ) (A:=aliveEvent σ T)
      (X 0) (V T) hx.paths.adapted.measurable (ho.raw.adapted.measurable) (NNReal.coe_pos.mpr ha)] at H
  have Hunit := unit_alive ho hbudget
  dsimp only at Hunit
  have hA : aliveEvent σ T = univ := Hunit.1
  have hD : NoJump.P.real {ζ | σ ζ ≤ T} = 0 := Hunit.2
  have hread : (∫ ζ in aliveEvent σ T, ∫ ω in (univ : Set Ω),
    Real.exp (-(∫ x, HeatStart.evolve (X 0 ω) a x ∂(V T ζ).toMeasure)) ∂P ∂NoJump.P) =
    dualRead W μ ν t a := by
    rw [hA,Measure.restrict_univ]
    have e : ∀ ζ : Unit, ∫ ω in (univ : Set Ω),
        Real.exp (-(∫ x, HeatStart.evolve (X 0 ω) a x ∂(V T ζ).toMeasure)) ∂P =
        dualRead W μ ν t a := by
      intro ζ
      cases ζ
      rw [Measure.restrict_univ]
      calc
        _ = ∫ _ : Ω, dualRead W μ ν t a ∂P := by
          apply integral_congr_ae
          filter_upwards [hx.paths.initial] with ω he
          rw [he]
          rfl
        _ = _ := by simp
    simp_rw [e]
    simp
  rw [hread,hD] at H
  simpa only [Measure.restrict_univ,Gaussian.pair,Branch.gapConst,zero_mul,zero_add,add_zero] using H

#print axioms dualRead_add
#print axioms unit_alive
#print axioms linear_read_error
end CriticalWhite
end SHEUnified.BoundaryFive
