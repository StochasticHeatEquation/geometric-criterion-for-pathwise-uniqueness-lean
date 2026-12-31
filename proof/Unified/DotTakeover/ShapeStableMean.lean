import Unified.Theory09.Stopping
import Unified.Theory09.Power
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Unified.DotTakeover.ShapeStableBand
import Unified.Theory09.BandPredictable

open MeasureTheory Filter Set Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeStableMean
open Unified.Theory09 Unified.Stable.Laplace Unified.DotTakeover.ShapeStableBand

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F}
  {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
  {ι : Type*} [Fintype ι] {b : ι → ℝ → ℝ}
  {φ : (ι → ℝ) → ℝ} {M : ℝ}

theorem jump_norm_bound (h : BoundedDerivatives φ M) (y z : ι → ℝ) :
    ‖φ (y+z)-φ y‖ ≤ M * ‖z‖ := by
  have hh := (convex_univ : Convex ℝ (univ : Set (ι → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.smooth.differentiable (by norm_num) x) (fun x _ => h.first x)
    (mem_univ y) (mem_univ (y+z))
  simpa using hh

theorem bandRawJump_simple (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ M) (n : ℕ) :
    ∃ v : Ω × Point → ℝ, SimpleWindow a F v ∧
      ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 →
        φ (pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p)) -
        φ (pastBand D μ X θ γ u b n ω p) = v (ω,p) := by
  classical
  have hp (i : ι) := predict_left_exp (P := P) (Z := bandRead D μ X θ γ u (b i) n)
    (band_adapted S hθ (hb i) n) ((bandRead_left S hθ (hb i) n).mono fun _ hw t _ => hw t)
  choose H hm _ he using hp
  let L := fun z : Ω × Point => fun i => -Real.log (H i (z.2.1,z.1))
  let G := markBand a θ γ u b n
  let v := fun z => φ (L z + G z) - φ (L z)
  have hs (i : ι) := bandTest_simple S hθ (hb i) n
  choose C hC using fun i => (hs i).bounded
  choose A hA using fun i => (hs i).support
  let U := ⋃ i, (A i).carrier
  have hUm : MeasurableSet U := MeasurableSet.iUnion (fun i => (A i).measurable)
  have hUfin : intensity a U ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_le (fun i => (A i).carrier))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).finite
  refine ⟨v,⟨?_,?_,⟨⟨U,hUm,hUfin⟩,?_⟩⟩,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => L (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hm i).log.neg.comp measurable_fst
    have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => G (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hs i).pred
    exact (h.smooth.continuous.measurable.comp (hy.add hz)).sub (h.smooth.continuous.measurable.comp hy)
  · have hM := (norm_nonneg _).trans (h.first 0)
    refine ⟨M * ∑ i, |C i|,fun z => (jump_norm_bound h _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (C i)))).mpr
    intro i
    exact (hC i z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))
  · intro z hz
    have hG : G z = 0 := by
      funext i
      exact hA i z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
    simp [v,hG]
  · filter_upwards [ae_all_iff.mpr he] with ω hw p hpos
    have eq : L (ω,p) = pastBand D μ X θ γ u b n ω p := by
      funext i
      simp only [L,pastBand,hw i _ hpos,Real.log_exp,neg_neg]
    simp only [v,G,eq]

theorem bandRawJump_compensated (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ M) (n : ℕ) (T : ℝ≥0) :
    compensatedBill D (fun _ => T) (fun ω p =>
      φ (pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p)) -
      φ (pastBand D μ X θ γ u b n ω p)) := by
  obtain ⟨v,hv,he⟩ := bandRawJump_simple S hb hθ h n
  obtain ⟨A,hA⟩ := hv.support
  obtain ⟨C,hC⟩ := hv.bounded
  have hi := MarkedPRM.finite_integrable A hv.pred hC hA P
  apply bill_compensation D hv.pred (isStoppingTime_const F T) (fun _ => le_rfl) he
  refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ p, ‖v (ω,p)‖ₑ ∂intensity a ∂P) (lintegral_mono fun ω => ?_) ?_
  · exact lintegral_mono' Measure.restrict_le_self le_rfl
  · rw [← lintegral_prod _ hv.pred.measurable.eNorm.aemeasurable]
    exact hi.hasFiniteIntegral

#print axioms jump_norm_bound
#print axioms bandRawJump_simple
#print axioms bandRawJump_compensated

theorem stable_band_path_mean (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, θ ω ≤ T) (h : BoundedDerivatives φ M) (n : ℕ)
    (hExpected : Integrable (fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal)
        (poissonVectorDrift a (bandHeat X θ b ω) (fun p => markBand a θ γ u b n (ω,p)) s)) P) :
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)
    let J := fun ω => ∫ p in before T,
      φ (pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p)) -
      φ (pastBand D μ X θ γ u b n ω p) ∂intensity a
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal)
        (poissonVectorDrift a (bandHeat X θ b ω) (fun p => markBand a θ γ u b n (ω,p)) s)
    Integrable Y P ∧ Integrable J P ∧ (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro v Y J H
  let K := fun ω => ∫ p in before T,
    φ (pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p)) -
    φ (pastBand D μ X θ γ u b n ω p) ∂D.N ω
  obtain ⟨hK,hJ,hcomp⟩ := bandRawJump_compensated S hb hθ h n T
  change Integrable K P at hK
  change Integrable J P at hJ
  change (∫ ω, K ω ∂P) = ∫ ω, J ω ∂P at hcomp
  have hH : Integrable H P := hExpected
  have heq : Y =ᵐ[P] fun ω => v + H ω + K ω := by
    filter_upwards [stable_band_nonlinear_path S hθ ht hb n h] with ω hw
    obtain ⟨_,hh⟩ := hw
    change H ω + K ω = Y ω - v at hh
    linarith
  have hh := (integrable_const v).add hH
  refine ⟨(hh.add hK).congr heq.symm,hJ,?_⟩
  rw [integral_congr_ae heq]
  change (∫ ω, (((fun _ : Ω => v) + H) + K) ω ∂P) = _
  rw [integral_add' hh hK,integral_add' (integrable_const v) hH,
    integral_const,probReal_univ,one_smul,hcomp]

#print axioms stable_band_path_mean

theorem bandLinear_simple (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ M) (n : ℕ) :
    ∃ v : Ω × Point → ℝ, SimpleWindow a F v ∧
      ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 →
        fderiv ℝ φ (pastBand D μ X θ γ u b n ω p) (markBand a θ γ u b n (ω,p)) = v (ω,p) := by
  classical
  have hp (i : ι) := predict_left_exp (P := P) (Z := bandRead D μ X θ γ u (b i) n)
    (band_adapted S hθ (hb i) n) ((bandRead_left S hθ (hb i) n).mono fun _ hw t _ => hw t)
  choose H hm _ he using hp
  let L := fun z : Ω × Point => fun i => -Real.log (H i (z.2.1,z.1))
  let G := markBand a θ γ u b n
  let v := fun z => fderiv ℝ φ (L z) (G z)
  have hs (i : ι) := bandTest_simple S hθ (hb i) n
  choose C hC using fun i => (hs i).bounded
  choose A hA using fun i => (hs i).support
  let U := ⋃ i, (A i).carrier
  have hUm : MeasurableSet U := MeasurableSet.iUnion (fun i => (A i).measurable)
  have hUfin : intensity a U ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_le (fun i => (A i).carrier))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).finite
  refine ⟨v,⟨?_,?_,⟨⟨U,hUm,hUfin⟩,?_⟩⟩,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => L (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hm i).log.neg.comp measurable_fst
    have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => G (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hs i).pred
    have hr := (h.smooth.continuous.measurable.comp (hy.add hz)).sub (h.smooth.continuous.measurable.comp hy)
    have he := vectorError_meas (vectorError_cont h) hy hz
    change Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => fderiv ℝ φ (L (p.1.2,p.1.1,p.2)) (G (p.1.2,p.1.1,p.2)))
    convert hr.sub he using 1
    funext p
    simp only [vectorError,Pi.sub_apply,Function.comp_apply,Pi.add_apply]
    ring
  · have hM := (norm_nonneg _).trans (h.first 0)
    refine ⟨M * ∑ i, |C i|,fun z => ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.first _) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (C i)))).mpr
    intro i
    exact (hC i z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))
  · intro z hz
    have hG : G z = 0 := by
      funext i
      exact hA i z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
    simp [v,hG]
  · filter_upwards [ae_all_iff.mpr he] with ω hw p hpos
    have eq : L (ω,p) = pastBand D μ X θ γ u b n ω p := by
      funext i
      simp only [L,pastBand,hw i _ hpos,Real.log_exp,neg_neg]
    simp only [v,G,eq]

theorem bandLinear_compensated (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ M) (n : ℕ) (T : ℝ≥0) :
    compensatedBill D (fun _ => T) (fun ω p =>
      fderiv ℝ φ (pastBand D μ X θ γ u b n ω p) (markBand a θ γ u b n (ω,p))) := by
  obtain ⟨v,hv,he⟩ := bandLinear_simple S hb hθ h n
  obtain ⟨A,hA⟩ := hv.support
  obtain ⟨C,hC⟩ := hv.bounded
  have hi := MarkedPRM.finite_integrable A hv.pred hC hA P
  apply bill_compensation D hv.pred (isStoppingTime_const F T) (fun _ => le_rfl) he
  refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ p, ‖v (ω,p)‖ₑ ∂intensity a ∂P) (lintegral_mono fun ω => ?_) ?_
  · exact lintegral_mono' Measure.restrict_le_self le_rfl
  · rw [← lintegral_prod _ hv.pred.measurable.eNorm.aemeasurable]
    exact hi.hasFiniteIntegral


#print axioms bandLinear_simple
#print axioms bandLinear_compensated

theorem signedMarkRate_linear_ae {g : Point → ι → ℝ} (hg : Integrable g (intensity a))
    (L : ℝ≥0 → ι → ℝ) (T : ℝ≥0) :
    ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) T)),
      signedMarkRate a (fun p => fderiv ℝ φ (L p.1) (g p)) s =
      fderiv ℝ φ (L s.toNNReal) (fun i => signedMarkRate a (fun p => g p i) s) := by
  have hi := hg.prod_right_ae
  let tm := (volume : Measure ℝ).comap NNReal.toReal
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext; simp
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hm : Measure.map NNReal.toReal (tm.restrict (Ioc 0 T)) =
      volume.restrict (Ioc (0:ℝ) (T:ℝ)) := by
    dsimp only [tm]
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  rw [← hm, he.ae_map_iff]
  filter_upwards [ae_restrict_of_ae hi] with t ht
  simp only [signedMarkRate,Real.toNNReal_coe]
  rw [(fderiv ℝ φ (L t)).integral_comp_comm ht]
  congr 1
  funext i
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm ht).symm

#print axioms signedMarkRate_linear_ae

theorem stable_band_linear_rate_actual (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ M) (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      let L := fun t i => bandRead D μ X θ γ u (b i) n ω t
      let g := fun p => markBand a θ γ u b n (ω,p)
      let R := fun s : ℝ => fderiv ℝ φ (L s.toNNReal) (fun i => signedMarkRate a (fun p => g p i) s)
      IntervalIntegrable R volume 0 (T:ℝ) ∧
      (∫ s in (0:ℝ)..(T:ℝ), R s) = ∫ p in before T, fderiv ℝ φ (L p.1) (g p) ∂intensity a := by
  obtain ⟨v,hv,he⟩ := bandLinear_simple S hb hθ h n
  obtain ⟨A,hA⟩ := hv.support
  obtain ⟨C,hC⟩ := hv.bounded
  have hi := MarkedPRM.finite_integrable A hv.pred hC hA P
  have hSections : ∀ᵐ ω ∂P, ∀ i,
      Integrable (fun p => bandTest a θ γ u (b i) n (ω,p)) (intensity a) :=
    ae_all_iff.mpr fun i => (band_sections D (bandTest_simple S hθ (hb i) n)).mono fun _ hs => hs.2
  filter_upwards [he, hi.prod_right_ae,hSections] with ω hw hI hG
  intro L g R
  let f := fun p : Point => fderiv ℝ φ (L p.1) (g p)
  have hf : IntegrableOn f (before T) (intensity a) := by
    refine hI.integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae (no_fixed_time a 0)] with p hp
    exact (hw p (lt_of_le_of_ne bot_le hp.symm)).symm
  obtain ⟨hRate,hEq⟩ := signed_rate_integral a f T hf
  have hg : Integrable g (intensity a) := integrable_pi_iff.mpr hG
  have hR : signedMarkRate a f =ᵐ[volume.restrict (Ioc (0:ℝ) (T:ℝ))] R :=
    signedMarkRate_linear_ae hg L T
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).mpr (hRate.congr hR),?_⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),← integral_congr_ae hR]
  exact hEq

theorem stable_band_heat_jump_path (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, θ ω ≤ T) (h : BoundedDerivatives φ M) (n : ℕ) :
    ∀ᵐ ω ∂P,
      let v := fun i => Gaussian.pair μ (b i)
      let Y := fun t i => bandProjection D μ X θ γ u (b i) n t ω
      let L := fun t i => bandRead D μ X θ γ u (b i) n ω t
      let g := fun p => markBand a θ γ u b n (ω,p)
      let H := fun s : ℝ => fderiv ℝ φ (L s.toNNReal) (bandHeat X θ b ω s)
      let jump := fun p : Point => φ (L p.1+g p)-φ (L p.1)
      let linear := fun p : Point => fderiv ℝ φ (L p.1) (g p)
      IntervalIntegrable H volume 0 (T:ℝ) ∧
      (∫ s in (0:ℝ)..(T:ℝ), H s) + (∫ p in before T, jump p ∂D.N ω) -
        (∫ p in before T, linear p ∂intensity a) = φ (Y T)-φ v := by
  filter_upwards [stable_band_nonlinear_path S hθ ht hb n h,
    stable_band_linear_rate_actual S hb hθ h n T] with ω hw hRate
  intro v Y L g H jump linear
  let R := fun s : ℝ => fderiv ℝ φ (L s.toNNReal) (fun i => signedMarkRate a (fun p => g p i) s)
  have eq (s : ℝ) :
    fderiv ℝ φ (L s.toNNReal) (poissonVectorDrift a (bandHeat X θ b ω) g s) = H s - R s := by
    unfold poissonVectorDrift H R
    exact map_sub _ _ _
  obtain ⟨hR,hI⟩ := hRate
  obtain ⟨hD,hE⟩ := hw
  change IntervalIntegrable R volume 0 (T:ℝ) at hR
  change (∫ s in (0:ℝ)..(T:ℝ), R s) = ∫ p in before T, linear p ∂intensity a at hI
  change IntervalIntegrable (fun s : ℝ => fderiv ℝ φ (L s.toNNReal)
      (poissonVectorDrift a (bandHeat X θ b ω) g s)) volume 0 (T:ℝ) at hD
  change (∫ s in (0:ℝ)..(T:ℝ), fderiv ℝ φ (L s.toNNReal)
      (poissonVectorDrift a (bandHeat X θ b ω) g s)) + (∫ p in before T, jump p ∂D.N ω) = φ (Y T)-φ v at hE
  simp_rw [eq] at hD hE
  have hH : IntervalIntegrable H volume 0 (T:ℝ) := by
    convert hD.add hR using 1
    funext s
    ring
  refine ⟨hH,?_⟩
  rw [intervalIntegral.integral_sub hH hR,hI] at hE
  linarith

#print axioms stable_band_linear_rate_actual
#print axioms stable_band_heat_jump_path

theorem stable_band_heat_jump_mean (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, θ ω ≤ T) (h : BoundedDerivatives φ M) (n : ℕ)
    (hExpected : Integrable (fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal)
        (bandHeat X θ b ω s)) P) :
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)
    let J := fun ω => ∫ p in before T, bandError D μ X θ γ u b φ n ω p ∂intensity a
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal) (bandHeat X θ b ω s)
    Integrable Y P ∧ Integrable J P ∧ (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro v Y J H
  let rawJump := fun ω p =>
    φ (pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p)) -
    φ (pastBand D μ X θ γ u b n ω p)
  let linear := fun ω p => fderiv ℝ φ (pastBand D μ X θ γ u b n ω p) (markBand a θ γ u b n (ω,p))
  let K := markBill D.N (fun _ => T) rawJump
  let R := markBill (fun _ => intensity a) (fun _ => T) rawJump
  let L := markBill (fun _ => intensity a) (fun _ => T) linear
  obtain ⟨hK,hR,hcomp⟩ := bandRawJump_compensated S hb hθ h n T
  obtain ⟨_,hL,_⟩ := bandLinear_compensated S hb hθ h n T
  change Integrable K P at hK
  change Integrable R P at hR
  change Integrable L P at hL
  change (∫ ω, K ω ∂P) = ∫ ω, R ω ∂P at hcomp
  obtain ⟨f,hf,he⟩ := bandRawJump_simple S hb hθ h n
  obtain ⟨g,hg,hgEq⟩ := bandLinear_simple S hb hθ h n
  obtain ⟨A,hA⟩ := hf.support
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.support
  obtain ⟨D₀,hD⟩ := hg.bounded
  have hi := MarkedPRM.finite_integrable A hf.pred hC hA P
  have hj := MarkedPRM.finite_integrable B hg.pred hD hB P
  have hJ : J =ᵐ[P] R-L := by
    filter_upwards [he,hgEq,hi.prod_right_ae,hj.prod_right_ae] with ω hw hz hi' hj'
    have hRaw : IntegrableOn (rawJump ω) (before T) (intensity a) := by
      refine hi'.integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae (no_fixed_time a 0)] with p hp
      exact (hw p (lt_of_le_of_ne bot_le hp.symm)).symm
    have hLinear : IntegrableOn (linear ω) (before T) (intensity a) := by
      refine hj'.integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae (no_fixed_time a 0)] with p hp
      exact (hz p (lt_of_le_of_ne bot_le hp.symm)).symm
    change (∫ p in before T, rawJump ω p - linear ω p ∂intensity a) = _
    rw [integral_sub hRaw hLinear]
    rfl
  have hH : Integrable H P := hExpected
  have heq : Y =ᵐ[P] fun ω => v + H ω + K ω - L ω := by
    filter_upwards [stable_band_heat_jump_path S hb hθ ht h n] with ω hw
    obtain ⟨_,hh⟩ := hw
    change H ω + K ω - L ω = Y ω - v at hh
    linarith
  have h₀ := (integrable_const v).add hH
  have h₁ := h₀.add hK
  refine ⟨(h₁.sub hL).congr heq.symm,(hR.sub hL).congr hJ.symm,?_⟩
  rw [integral_congr_ae heq,integral_congr_ae hJ]
  change (∫ ω, ((((fun _ : Ω => v) + H) + K)-L) ω ∂P) = _ + _ + ∫ ω, (R-L) ω ∂P
  rw [integral_sub' h₁ hL,integral_add' h₀ hK,integral_add' (integrable_const v) hH,
    integral_const,probReal_univ,one_smul,integral_sub' hR hL,hcomp]
  ring

#print axioms stable_band_heat_jump_mean

theorem scalar_right_joint_ae {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∃ V : Ω × ℝ → ℝ, Measurable V ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ, V (ω,s) = Y s.toNNReal ω := by
  classical
  obtain ⟨B,hB,hBm,hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let g := fun t ω => if ω ∈ B then 0 else Y t ω
  have hg : ∀ t, Measurable (g t) := fun t => Measurable.ite hBm measurable_const (hm t)
  have hgc (ω : Ω) : IsRightContinuous (fun t => g t ω) := by
    by_cases h : ω ∈ B
    · simp only [g,h,ite_true]
      exact fun t => continuous_const.continuousWithinAt
    · simp only [g,h,ite_false]
      exact by_contra fun hn => h (hB hn)
  have he : ∀ᵐ ω ∂P, ω ∉ B := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hNull
  refine ⟨fun p => g p.2.toNNReal p.1, ?_,?_⟩
  · let step (n : ℕ) (p : Ω × ℝ) :=
      g (((⌈(p.2.toNNReal : ℝ) * n⌉₊ : ℝ) / n).toNNReal) p.1
    have hm (n : ℕ) : Measurable (step n) := by
      have h : Measurable (fun p : Ω × ℕ => g ((p.2 : ℝ) / n).toNNReal p.1) :=
        measurable_from_prod_countable_left fun k => hg ((k : ℝ) / n).toNNReal
      exact h.comp (measurable_fst.prodMk (Nat.measurable_ceil.comp
        ((NNReal.continuous_coe.measurable.comp
          (continuous_real_toNNReal.measurable.comp measurable_snd)).mul measurable_const)))
    apply measurable_of_tendsto_metrizable hm
    apply tendsto_pi_nhds.mpr
    intro p
    let t := p.2.toNNReal
    apply (continuousWithinAt_Ioi_iff_Ici.mp (hgc p.1 t)).tendsto.comp
      (f := fun n : ℕ => ((⌈(t : ℝ) * n⌉₊ : ℝ) / n).toNNReal)
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto _).comp h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr ((le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr
        (Nat.le_ceil _))
  · filter_upwards [he] with ω hw s
    exact ite_eq_right hw

theorem halfDrift_joint_ae (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f) :
    ∃ V : Ω × ℝ → ℝ, Measurable V ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ, V (ω,s) = halfDrift X f ω s := by
  let Y := fun t ω => (1/2:ℝ)*Gaussian.pair (X t ω) (deriv (deriv f))
  have hm (t : ℝ≥0) : Measurable (Y t) := measurable_const.mul
    ((pair_meas (second_test hf)).comp ((S.paths.adapted t).mono (F.le t) le_rfl))
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω) := by
    filter_upwards [S.paths.cadlag] with ω hw
    exact hw.isRightContinuous.continuous_comp (continuous_const.mul (pair_cont (second_test hf)))
  exact scalar_right_joint_ae hm hc

#print axioms scalar_right_joint_ae
#print axioms halfDrift_joint_ae

theorem stable_band_heat_integrable_massCap (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap)
    (h : BoundedDerivatives φ M) (n : ℕ) :
    Integrable (fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal)
        (bandHeat X θ b ω s)) P := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure ν := ⟨by simp [ν,measure_Ioc_lt_top.ne]⟩
  choose V hV hVe using fun i => halfDrift_joint_ae S (hb i)
  have hp (i : ι) := predict_left_exp (P := P) (Z := bandRead D μ X θ γ u (b i) n)
    (band_adapted S hθ (hb i) n) ((bandRead_left S hθ (hb i) n).mono fun _ hw t _ => hw t)
  choose Q hQ _ hQe using hp
  let L := fun p : Ω × ℝ => fun i => -Real.log (Q i (p.2.toNNReal,p.1))
  let W := fun p : Ω × ℝ => fun i =>
    if (p.2.toNNReal : WithTop ℝ≥0) ≤ (θ p.1 : WithTop ℝ≥0) then V i p else 0
  let G := fun p : Ω × ℝ => fderiv ℝ φ (L p) (W p)
  have hLm : Measurable L := by
    apply Measurable.of_eval
    intro i
    have hm := (hQ i).mono (SheTheorem.predictable_le_ambient F) le_rfl
    exact (hm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).log.neg
  have hWm : Measurable W := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (cut_measurable hθ) (hV i) measurable_const
  have hGm : Measurable G := by
    have hr := (h.smooth.continuous.measurable.comp (hLm.add hWm)).sub (h.smooth.continuous.measurable.comp hLm)
    have he := vectorError_meas (vectorError_cont h) hLm hWm
    change Measurable (fun p : Ω × ℝ => fderiv ℝ φ (L p) (W p))
    convert hr.sub he using 1
    funext p
    simp only [vectorError,Pi.sub_apply,Function.comp_apply,Pi.add_apply]
    ring
  have hVQ : ∀ᵐ ω ∂P, (∀ i s, V i (ω,s) = halfDrift X (b i) ω s) ∧
      ∀ i t, 0 < t → Q i (t,ω) = Real.exp (-bandRead D μ X θ γ u (b i) n ω t) := by
    exact (ae_all_iff.mpr hVe).and (ae_all_iff.mpr hQe)
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂ν,
      G (ω,s) = fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal)
        (bandHeat X θ b ω s) := by
    filter_upwards [hVQ] with ω hw
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hl : L (ω,s) = fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal := by
      funext i
      simp only [L,hw.2 i _ (Real.toNNReal_pos.mpr hs.1),Real.log_exp,neg_neg]
    have hW : W (ω,s) = bandHeat X θ b ω s := by
      funext i
      have ht : (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) ↔ s ≤ (θ ω:ℝ) := by
        rw [WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
      by_cases hle : s ≤ (θ ω:ℝ)
      · change (if (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) then V i (ω,s) else 0) = _
        rw [if_pos (ht.mpr hle),hw.1 i s]
        simp [bandHeat,hle]
      · change (if (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) then V i (ω,s) else 0) = _
        rw [if_neg (fun h => hle (ht.mp h))]
        simp [bandHeat,hle]
    simp only [G,hl,hW]
  choose C hC using fun i => (second_test (hb i)).2.exists_bound_of_continuous (second_test (hb i)).1.continuous
  let B := ∑ i, (1/2:ℝ)*|C i| *(cap:ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hM := (norm_nonneg _).trans (h.first 0)
  have hBound : ∀ᵐ p ∂P.prod ν, ‖G p‖ ≤ M*B := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hGm.norm measurable_const)).mpr
    filter_upwards [hVQ] with ω hw
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (θ ω:ℝ) from ae_iff.mpr (by simp))] with s hs hne
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.first _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left ?_ hM)
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    have ht : (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) ↔ s ≤ (θ ω:ℝ) := by
      rw [WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
    by_cases hle : s ≤ (θ ω:ℝ)
    · have hlt : s.toNNReal < θ ω := by
        rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
        exact lt_of_le_of_ne hle hne
      have hmass : ((X s.toNNReal ω).mass : ℝ) ≤ cap := by
        by_contra! H
        exact (hlt.trans_le (hcap ω)).not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr H))
      have hh : ‖halfDrift X (b i) ω s‖ ≤ (1/2:ℝ)*|C i| *(cap:ℝ) := by
        unfold halfDrift Gaussian.drift
        rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        have hbnd := Clock.pairing_bound (fun y => (hC i y).trans (le_abs_self _)) (X s.toNNReal ω)
        have hpair := hbnd.trans (mul_le_mul_of_nonneg_left hmass (abs_nonneg _))
        exact (mul_le_mul_of_nonneg_left hpair (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
      have hW : W (ω,s) i = halfDrift X (b i) ω s := by
        change (if (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) then V i (ω,s) else 0) = _
        rw [if_pos (ht.mpr hle),hw.1 i s]
      rw [hW]
      exact hh.trans (Finset.single_le_sum (f := fun j => (1/2:ℝ) * |C j| * (cap:ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i))
    · change ‖(if (s.toNNReal : WithTop ℝ≥0) ≤ (θ ω : WithTop ℝ≥0) then V i (ω,s) else 0)‖ ≤ B
      rw [if_neg (fun h => hle (ht.mp h)),norm_zero]
      exact hB
  have hInt : Integrable G (P.prod ν) := (integrable_const (M*B)).mono' hGm.aestronglyMeasurable hBound
  refine hInt.integral_prod_left.congr ?_
  filter_upwards [hEq] with ω hw
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  exact integral_congr_ae hw

#print axioms stable_band_heat_integrable_massCap

theorem stable_shapeStop_band_mean (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (A j : ℝ) (hA : 0 < A) (cap : ℕ) (T t : ℝ≥0) (h : BoundedDerivatives φ M) (n : ℕ) :
    let σ := shapeStop X u A j cap T t
    let θ := endTime σ T
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)
    let J := fun ω => ∫ p in before T, bandError D μ X θ γ u b φ n ω p ∂intensity a
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal) (bandHeat X θ b ω s)
    Integrable Y P ∧ Integrable J P ∧ (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro σ θ v Y J H
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθeq (ω) : (θ ω : WithTop ℝ≥0) = σ ω := endTime_eq ht ω
  have hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)) := by
    simp_rw [hθeq]
    exact shapeStop_time S.paths hA j cap T t
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,hθeq]
    exact hs ω
  have hT (ω) : θ ω ≤ T := (hcap ω).trans (Clock.massStop_le ..)
  exact stable_band_heat_jump_mean S hb hθ hT h n (stable_band_heat_integrable_massCap S hb hθ cap hcap h n)

#print axioms stable_shapeStop_band_mean
end Unified.DotTakeover.ShapeStableMean
