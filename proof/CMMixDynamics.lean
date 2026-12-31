import CMB106
import CMSliceWalsh

/-! Assemble all-times tested identities. Only a countable dense set of
times is disintegrated. Smooth compact support and weak continuity give
pathwise drift integrability and continuity of its primitive. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified Unified.Local16
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
namespace DotCM.Mix
open Canon
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ γ : ℝ}

open Gaussian (pair drift IsTest)

theorem pair_cont {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    Continuous (fun μ => pair μ ψ) := by
  obtain ⟨B,hB⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  exact FiniteMeasure.continuous_integral
    (BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.1.continuous B hB)

theorem second_test {ψ : ℝ → ℝ} (hψ : IsTest ψ) : IsTest (deriv (deriv ψ)) :=
  ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψ.1).2).2,hψ.2.deriv.deriv⟩

def accumulated (X : Paths.Process Ω) (ψ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in Ioc (0:ℝ) (t:ℝ), drift X ψ ω s

theorem accumulated_meas {X : Paths.Process Ω} {g : Ω → FiniteMeasure ℝ} {u : Paths.Field Ω}
    (hd : Shift.RandomPaths P F 2 g X u) {ψ : ℝ → ℝ} (hψ : IsTest ψ) (t : ℝ≥0) :
    Measurable (accumulated X ψ t) := by
  classical
  haveI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  let A := {ω | Continuous (fun s => X s ω)}
  have ha : ∀ᵐ ω ∂P, ω ∈ A := hd.gaussian rfl
  have ma : MeasurableSet A :=
    (measurableSet_of_null (show P Aᶜ = 0 from ha)).of_compl
  let D := fun s : ℝ => A.indicator (fun ω => drift X ψ ω s)
  have hc (ω : Ω) : Continuous (fun s => D s ω) := by
    by_cases h : ω ∈ A
    · simp only [D,indicator_of_mem h]
      exact (pair_cont (second_test hψ)).comp
        ((show Continuous (fun s => X s ω) from h).comp continuous_real_toNNReal)
    · simp only [D,indicator_of_notMem h]
      exact continuous_const
  have hm (s : ℝ) : Measurable (D s) :=
    ((pair_cont (second_test hψ)).measurable.comp
      ((hd.adapted _).mono (F.le _) le_rfl)).indicator ma
  have h : Measurable (fun z : Ω × ℝ => D z.2 z.1) :=
    (measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap
  have h' : Measurable (fun ω => ∫ s in Ioc (0:ℝ) (t:ℝ), D s ω) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  apply h'.congr_ae (μ:=P)
  filter_upwards [ha] with ω hω
  simp only [D,indicator_of_mem hω,accumulated]

omit m in
theorem accumulated_cont {X : Paths.Process Ω} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    (∀ t : ℝ≥0, IntegrableOn (drift X ψ ω) (Ioc 0 (t:ℝ)) volume) ∧
      Continuous (fun t => accumulated X ψ t ω) := by
  have hd : Continuous (drift X ψ ω) :=
    (pair_cont (second_test hψ)).comp (hc.comp continuous_real_toNNReal)
  refine ⟨fun t => (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
    (hd.intervalIntegrable _ _),?_⟩
  have h : Continuous (fun x => ∫ s in (0:ℝ)..x, drift X ψ ω s) :=
    intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 0
  exact (h.comp NNReal.continuous_coe).congr
    (fun t => intervalIntegral.integral_of_le t.coe_nonneg)

variable {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {f : Strong.Reader WhiteData}
    (ν : Measure (FiniteMeasure ℝ)) [IsProbabilityMeasure ν]

variable {X : Paths.Process (Sample W ν)} {ψ : ℝ → ℝ}

set_option maxHeartbeats 1400000 in
theorem up_dynamics (hd : Shift.RandomPaths (law W ν) (history W ν) 2 (start W ν)
      X (leftDensity X)) (hψ : IsTest ψ)
    (J : ℝ≥0 → Sample W ν → ℝ) (mj : ∀ t, Measurable (J t))
    (cj : ∀ z, Continuous (fun t => J t z))
    (hs : ∀ᵐ μ ∂ν, Shift.Dynamics P (fun _ => μ)
      (fun t ω => X t (slice W ν μ ω)) ψ (fun t ω => J t (slice W ν μ ω))) :
    Shift.Dynamics (law W ν) (start W ν) X ψ J := by
  let L := fun t z => pair (X t z) ψ
  let R := fun t z => pair (start W ν z) ψ + (1/2:ℝ)*accumulated X ψ t z + J t z
  have he (t : ℝ≥0) : ∀ᵐ z ∂law W ν, L t z = R t z := by
    have hm : Measurable (L t) :=
      (pair_cont hψ).measurable.comp ((hd.adapted t).mono ((history W ν).le t) le_rfl)
    have hn : Measurable (R t) :=
      (((pair_cont hψ).measurable.comp (input_meas W ν).snd).add
        ((accumulated_meas hd hψ t).const_mul _)).add (mj t)
    apply up W ν (measurableSet_eq_fun hm hn)
    filter_upwards [hs] with μ hμ
    filter_upwards [hμ] with ω hw using (hw.2 t).2.2.2
  filter_upwards [hd.gaussian rfl,ae_all_iff.mpr fun i => he (TopologicalSpace.denseSeq ℝ≥0 i)]
    with z hz hq
  obtain ⟨hi,hc⟩ := accumulated_cont (X:=X) (ω:=z) hz hψ
  have hl : Continuous (fun t => L t z) := (pair_cont hψ).comp hz
  have hr : Continuous (fun t => R t z) :=
    (continuous_const.add (continuous_const.mul hc)).add (cj z)
  have hall := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hl hr (funext hq)
  exact ⟨hψ.1.continuous.integrable_of_hasCompactSupport hψ.2,fun t =>
    ⟨hψ.1.continuous.integrable_of_hasCompactSupport hψ.2,
      (second_test hψ).1.continuous.integrable_of_hasCompactSupport (second_test hψ).2,
      hi t,congrFun hall t⟩⟩

set_option maxHeartbeats 2000000 in
theorem ordinary_random (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hf : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K f) :
    OrdinarySolution (driver W ν) ξ γ (start W ν) (ordinary W ν (solution f)) := by
  let X := ordinary W ν (solution f)
  have hd := random_paths W ν hξ hγ hf
  refine ⟨hd,fun ψ hψ => ?_⟩
  let H := tested ξ γ X ψ
  have p : PredictableField (history W ν) H := by
    unfold H
    rw [test_eq hξ hγ]
    exact Gaussian.predictable_integrand (amplitude_pred (whole hξ).scheme γ hd.predictable)
      1 (hψ.1.continuous.measurable.comp measurable_snd)
  have hs (μ : FiniteMeasure ℝ) := (section_solution W ν hξ hγ hf μ).equation ψ hψ
  choose k l hk using hs
  have hi : LocallySquareIntegrable (law W ν) H := up_local W ν p l
  have he := slice_local W ν p k hi l
  have hv := localIntegral_spec (driver W ν) p hi
  refine ⟨p,hi,up_dynamics W ν hd hψ _
    (fun t => ((hv.2.2.1 t).measurable.mono ((history W ν).le t) le_rfl).const_mul _)
    (fun z => continuous_const.mul (hv.1.1 z)) ?_⟩
  filter_upwards [he] with μ hμ
  filter_upwards [hk μ,hμ] with ω hw h
  refine ⟨hw.1,fun t => ?_⟩
  rw [h t]
  exact hw.2 t

end DotCM.Mix
#check @DotCM.Mix.pair_cont
#print axioms DotCM.Mix.pair_cont
#check @DotCM.Mix.second_test
#print axioms DotCM.Mix.second_test
#check @DotCM.Mix.accumulated_meas
#print axioms DotCM.Mix.accumulated_meas
#check @DotCM.Mix.accumulated_cont
#print axioms DotCM.Mix.accumulated_cont
#check @DotCM.Mix.up_dynamics
#print axioms DotCM.Mix.up_dynamics
#check @DotCM.Mix.ordinary_random
#print axioms DotCM.Mix.ordinary_random
