import Unified.Theory15.WeakPastDetectionStrict
import Unified.Theory15.WeakPastDetectionReduction
import Unified.Theory15.WeakPastDetectionRestart

/-! The strict exponent and the main weight are consequences here.
Four other weights can be supplied separately. Neither the particular
supplied limit nor its measurability or its hit probabilities are inputs
to the spectral part. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology ENat
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15
universe v
variable {K : Law} {α γ b k ρ : ℝ} {Φ : FM → ℝ}

def boundaryFourWeights (K : Law) (k ρ : ℝ) : Prop :=
  (∃ B, CriticalGeometry.unitWeight K k ρ 128 (1/2) B) ∧
  (∃ C, CriticalGeometry.unitWeight K k ρ 256 (1/4) C) ∧
  (∃ D, CriticalGeometry.unitWeight K k ρ 256 (3/4) D) ∧
  (∃ E, CriticalGeometry.unitWeight K k ρ 256 (254/1020) E)

theorem four_to_boundary_five {A : ℝ} (ha : 0 ≤ A)
    (main : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s wide ν ≤ A * s^ρ * wide ν)
    (extra : boundaryFourWeights K k ρ) :
    ∃ L : ℝ, CriticalGeometry.fiveWeights K k ρ L := by
  obtain ⟨⟨B,hb⟩,⟨C,hc⟩,⟨D,hd⟩,⟨E,he⟩⟩ := extra
  have first : CriticalGeometry.unitWeight K k ρ 128 (1/4) A := by
    intro s hs us ν
    exact (main s ⟨hs,us⟩ ν).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (boundary_wide_nonneg ν)) (by positivity))
  let L := max A (max B (max C (max D E)))
  have raise {d p c : ℝ} (h : CriticalGeometry.unitWeight K k ρ d p c) (le : c ≤ L) :
      CriticalGeometry.unitWeight K k ρ d p L := by
    intro s hs us ν
    exact (h s hs us ν).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le (by positivity))
      (add_nonneg (CriticalGeometry.wideNonneg ν _) (by
        have h₁ := CriticalGeometry.heatMomentNonneg ν 1
        have hD := CriticalGeometry.heatMomentNonneg ν d
        unfold CriticalGeometry.powerWeight
        positivity)))
  refine ⟨L,ha.trans (le_max_left _ _),raise first (le_max_left _ _),raise hb ?_,
    raise hc ?_,raise hd ?_,raise he ?_⟩
  all_goals simp [L,le_max_iff]

set_option maxHeartbeats 2100000 in
theorem actual_boundary_strict_and_main (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (hp : ρ ∈ Ioc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (low : positiveBoxes Φ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s Φ μ = s^ρ * Φ μ) :
    Real.sqrt b < b^ρ ∧ ρ < 1/2 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) s wide μ ≤ C * s^ρ * wide μ := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨C,hc,main⟩ := actual_boundary_main_weight actual hb surv ⟨hp.1.le,hp.2⟩ mf dom low eig
  obtain ⟨L,hl,off⟩ := boundary_drift_of_local_survival actual hb surv
  have dr (ν : State) (hn : ν ∉ box Y Z L) :
      act (transition K (powerIndex α γ) b) V ν ≤ b^(3/2:ℝ)*V ν := by
    have h := off ν.val (fun h => hn ⟨h.1,h.2⟩)
    rw [← restore_V,read_act (f:=V) (measurable_weight my mz (1/4) 8),restoreZero_val,
      Real.sqrt_eq_rpow] at h
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact h
  have range : b^ρ ∈ Icc (Real.sqrt b) 1 := by
    rw [Real.sqrt_eq_rpow]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge hb.1 bi.2.le hp.2,
      Real.rpow_le_one hb.1.le bi.2.le hp.1.le⟩
  have strict := boundary_strict_radius_of_growth actual bi hl range hc dr
    (boundary_growth_from_main actual bi main)
  refine ⟨strict,lt_of_le_of_ne hp.2 ?_,C,hc,main⟩
  intro he
  rw [he,← Real.sqrt_eq_rpow] at strict
  exact lt_irrefl _ strict

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {B : Ω → Measure ℝ} {T : ℝ}

/-- Same supplied B, same original continuous density, and the original
conditional probabilities. The positivity criterion concerns positive
lag only. The formula itself includes zero lag. -/
def boundaryMeasuredLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (K : Law) (μ : FM)
    (X : Paths.Process Ω) (T : ℝ) (B : Ω → Measure ℝ) : Prop :=
  Measurable[beforeTerminal F T] B ∧ Measurable B ∧ IsProbabilityMeasure (P.map B) ∧
  (∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
    B w (recoveredBoundary X T w)ᶜ = 0 ∧ (B w = 0 ↔ recoveredBoundary X T w = ∅) ∧
    (∀ U : Set ℝ, IsOpen U → (0 < B w U ↔ (recoveredBoundary X T w ∩ U).Nonempty)) ∧
    ∀ f : ℝ → ℝ≥0, Continuous f →
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
      (B w).support = frontier {z | f z = 0}) ∧
  ∀ U : Set ℝ, IsOpen U →
    MeasurableSet[beforeTerminal F T] {w | 0 < B w U} ∧
    (P.map B) {ν | 0 < ν U} = K T.toNNReal μ (openBoundaryTest U) ∧
    (0 < (P.map B) {ν | 0 < ν U} ↔ μ ≠ 0 ∧ U.Nonempty) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ T →
      P[({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
        fun w => (K s.toNNReal (X (T-s).toNNReal w)).real (openBoundaryTest U)) ∧
    ∀ s : ℝ, 0 < s → s ≤ T → ∀ᵐ w ∂P,
      0 < P[({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] w ↔
        X (T-s).toNNReal w ≠ 0 ∧ U.Nonempty

set_option maxHeartbeats 2500000 in
/-- Supplied eigenfunction and supplied B. No choice of either witness
inside the proof can change which measure the conclusion concerns. -/
theorem given_boundary_four_weights (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (dy : ∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d)
    (surv : localSurvival K (powerIndex α γ) b)
    (hp : ρ ∈ Ioc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν)
    (low : positiveBoxes Φ) {D θ : ℝ} (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus (powerIndex α γ) s Φ ν = s^ρ * Φ ν)
    (extra : boundaryFourWeights K (powerIndex α γ) ρ)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (CriticalGeometry.boundaryDensity Φ X (powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    boundaryMeasuredLaw P F K μ X T B := by
  obtain ⟨_,hr,C,hc,main⟩ := actual_boundary_strict_and_main
    (weak_dyadic_data sol ht).1 hb surv hp mf dom low eig
  obtain ⟨_,hw⟩ := four_to_boundary_five hc main extra
  obtain ⟨pre,mb,pr,path,law⟩ := given_boundary_half_support_law sol ht hp.1 hr mf dom low hθ
    reg hw (eig (1/2) ⟨by norm_num,by norm_num⟩) hb dy surv lim
  have supp := path.mono fun _ h => h.1
  refine ⟨pre,mb,pr,path,?_⟩
  intro U hu
  obtain ⟨meas,prob,cond⟩ := law U hu
  exact ⟨meas,prob,supplied_open_mass_probability_pos_iff sol ht pre supp U hu,cond,
    given_open_conditional_pos_iff sol ht supp U hu⟩

set_option maxHeartbeats 3000000 in
/-- The same normalized witness has the strict exponent, every ratio,
Holder regularity and a dyadic limit. Four extra estimates are required
only for support and the conditional hit probabilities. -/
theorem actual_boundary_measure_four (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    Real.sqrt b < r ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s wide ν ≤ C * s^ρ * wide ν) ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      (∃ B : Ω → Measure ℝ, Measurable[beforeTerminal F T] B ∧ Measurable B ∧
        IsProbabilityMeasure (P.map B) ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        ∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
      ∀ B : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) →
        (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) → boundaryFourWeights K k ρ →
          boundaryMeasuredLaw P F K μ X T B := by
  obtain ⟨hp,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig,V,pre,mb,pr,fin,lim,_⟩ :=
    actual_dyadic_limit sol ht hb surv sm
  obtain ⟨hr,strict,main⟩ := actual_boundary_strict_and_main (weak_dyadic_data sol ht).1
    hb surv hp mf dom low eig
  refine ⟨hr.trans_eq eq,⟨hp.1,strict⟩,eq,main,Φ,mf,bf,z,dom,p,norm,low,holder,eig,
    ⟨V,pre,mb,pr,fin,lim⟩,?_⟩
  intro B given dy extra
  obtain ⟨_,_,reg⟩ := holder
  exact given_boundary_four_weights sol ht hb dy surv hp mf dom low
    (by norm_num : (0:ℝ)<1/8) reg eig extra given

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.four_to_boundary_five
#print axioms Unified.Local17.Physical.four_to_boundary_five
#check @Unified.Local17.Physical.actual_boundary_strict_and_main
#print axioms Unified.Local17.Physical.actual_boundary_strict_and_main
#check @Unified.Local17.Physical.given_boundary_four_weights
#print axioms Unified.Local17.Physical.given_boundary_four_weights
#check @Unified.Local17.Physical.actual_boundary_measure_four
#print axioms Unified.Local17.Physical.actual_boundary_measure_four
