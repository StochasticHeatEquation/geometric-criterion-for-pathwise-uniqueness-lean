import Unified.DotTakeover.ManyLogWindowsRead

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogProjection
open Unified.ManyLog (Data Windows Pair)
open Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (piMass obs)
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (meshSize)
universe w
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1400000

def oneMean {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{w} α γ)
    (i j : ℕ) (z : ℝ×ℝ) : ℝ :=
  ∫ ω, observation p.X p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
    d.b w.H w.c₀ w.C₀ w.C₁ w.R ((grid d w i).Δ (massPower α γ)) z.1 z.2 j ω ∂p.Q

/-- Every one of the original sample readings has an actual jointly
measurable version, with the same expectation and values in [0,1]. -/
theorem oneMean_data {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : Pair.{w} α γ) (i j : ℕ) :
    Measurable (oneMean d w p i j) ∧ ∀ z, 0≤oneMean d w p i j z ∧ oneMean d w p i j z≤1 := by
  letI := p.law_probability d.admissible
  have hQP : p.Q≪p.P := withDensity_absolutelyContinuous _ _
  have ho := _root_.Unified.ManyLog.Ordinary.strong_order p.coef d.admissible p.upper p.lower
  obtain ⟨X',Y',Z',_,my,mz,hEq⟩ := actual_joint_version
    (_root_.Unified.ManyLog.Ordinary.weak p.upper) (_root_.Unified.ManyLog.Ordinary.weak p.lower) ho
  have hae : ∀ᵐ ω ∂p.Q, ∀ t, Y' t ω=p.Y t ω ∧ Z' t ω=gapState p.X p.Y t ω :=
    (hEq.filter_mono hQP.ae_le).mono fun ω h t => (h t).2
  let h := _root_.Unified.ManyLog.h i
  let u := w.u i
  let Δ := (grid d w i).Δ (massPower α γ)
  let F := fun z : ℝ×ℝ => ∫ ω, versionObservation Y' Z' h u (k α γ) d.b w.H w.c₀ w.C₀ w.C₁ w.R Δ z.1 z.2 j ω ∂p.Q
  have heq : oneMean d w p i j = F := by
    funext z
    unfold oneMean F
    change (∫ ω, observation p.X p.Y h u (k α γ) d.b w.H w.c₀ w.C₀ w.C₁ w.R Δ z.1 z.2 j ω ∂p.Q) = _
    apply integral_congr_ae
    filter_upwards [hae] with ω hw
    have he : ω∈earlySet p.Y h u (k α γ) w.H w.c₀ w.C₀ z.1 z.2 ↔
        ω∈earlySet Y' h u (k α γ) w.H w.c₀ w.C₀ z.1 z.2 := by
      simp only [earlySet,Set.mem_setOf_eq,(hw (s1 h u z.1)).1]
    have hg : ω∈goodSet p.Y h u (k α γ) d.b w.C₁ w.R Δ z.1 z.2 j ↔
        ω∈goodSet Y' h u (k α γ) d.b w.C₁ w.R Δ z.1 z.2 j := by
      simp only [goodSet,Set.mem_setOf_eq,(hw (Unified.DotTakeover.Occupation.sampleTime (v0 h u z.1) Δ j)).1]
    unfold observation versionObservation
    by_cases hh : ω∈earlySet p.Y h u (k α γ) w.H w.c₀ w.C₀ z.1 z.2 ∩
        goodSet p.Y h u (k α γ) d.b w.C₁ w.R Δ z.1 z.2 j
    · rw [indicator_of_mem hh,indicator_of_mem (show ω∈earlySet Y' h u (k α γ) w.H w.c₀ w.C₀ z.1 z.2 ∩
        goodSet Y' h u (k α γ) d.b w.C₁ w.R Δ z.1 z.2 j from ⟨he.mp hh.1,hg.mp hh.2⟩)]
      rw [normalizedMeasure,(hw (Unified.DotTakeover.Occupation.sampleTime (v0 h u z.1) Δ j)).2,Measure.smul_apply,smul_eq_mul]
      rfl
    · rw [indicator_of_notMem hh,indicator_of_notMem (show ω∉earlySet Y' h u (k α γ) w.H w.c₀ w.C₀ z.1 z.2 ∩
        goodSet Y' h u (k α γ) d.b w.C₁ w.R Δ z.1 z.2 j from fun h=>hh ⟨he.mpr h.1,hg.mpr h.2⟩)]
  rw [heq]
  refine ⟨?_,?_⟩
  · have hmeas := versionObservation_meas (h:=h) (k:=k α γ) (bstar:=d.b) (c0:=w.c₀)
      (C0:=w.C₀) (C1:=w.C₁) (R0:=w.R) my mz (w.u_pos i) (by linarith [w.H_large]) Δ j
    exact (hmeas.stronglyMeasurable.integral_prod_right' (ν:=p.Q)).measurable
  · intro z
    simpa [F] using (generic_mean_sum_bounds (Q:=p.Q) 1
      (fun _ ω=>versionObservation Y' Z' h u (k α γ) d.b w.H w.c₀ w.C₀ w.C₁ w.R Δ z.1 z.2 j ω)
      (fun _ ω=>versionObservation_bounds Y' Z' h u (k α γ) d.b w.H w.c₀ w.C₀ w.C₁ w.R Δ z.1 z.2 j ω))

local instance : IsFiniteMeasure (volume.restrict sampleTimes) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleTimes,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
local instance : IsFiniteMeasure (volume.restrict sampleCenters) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleCenters,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

theorem bracket_finite_sum (J : ℕ) (f : ℕ→ℝ×ℝ→ℝ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j z, 0≤f j z ∧ f j z≤1) :
    bracket (fun z=>∑ j ∈ Finset.range J, f j z) =
      ∑ j ∈ Finset.range J, bracket (f j) := by
  have hx (t : ℝ) (j : ℕ) : IntegrableOn (fun x=>f j (t,x)) sampleCenters := by
    apply (integrable_const (1:ℝ)).mono' ((hf j).comp measurable_prodMk_left).aestronglyMeasurable
    exact ae_of_all _ fun x=>by change ‖f j (t,x)‖≤1; rw [Real.norm_of_nonneg (hb j (t,x)).1]; exact (hb j (t,x)).2
  have ht (j : ℕ) : IntegrableOn (fun t=>∫ x in sampleCenters, f j (t,x)) sampleTimes :=
    (bounded_read_integrable (f j) (hf j) (hb j)).integral_prod_left
  unfold bracket
  simp_rw [integral_finsetSum _ (fun j _=>hx _ j)]
  exact integral_finsetSum _ (fun j _=>ht j)

/-- The original paper's integrated sum and ManyLog.Windows's sum
of actual physical observations are equal, including all endpoints. -/
theorem same_sample_sum {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : Pair.{w} α γ) (i : ℕ) :
    bracket (paperReadSum p.Q p.X p.Y (grid d w i) α γ w.H w.c₀ w.C₀ w.C₁ w.R) =
      ∑ j ∈ Finset.range (w.J d i), w.sample d p i j := by
  obtain ⟨hh,hq,_,_,_,hJ⟩ := grid_scalars d w i
  unfold paperReadSum readSum
  change bracket (fun z=>∑ j ∈ Finset.range ((grid d w i).J (massPower α γ)),
    ∫ ω, observation p.X p.Y (meshSize i) ((grid d w i).q:ℝ) (k α γ) d.b w.H w.c₀ w.C₀ w.C₁ w.R
      ((grid d w i).Δ (massPower α γ)) z.1 z.2 j ω ∂p.Q) = _
  rw [hh,hq,hJ]
  change bracket (fun z=>∑ j ∈ Finset.range (w.J d i), oneMean d w p i j z) = _
  rw [bracket_finite_sum _ _ (fun j=>(oneMean_data d w p i j).1) (fun j=>(oneMean_data d w p i j).2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold bracket Windows.sample _root_.Unified.ManyLog.Windows.bracket _root_.Unified.ManyLog.Windows.slab
  change (∫ t in sampleTimes, ∫ x in sampleCenters, oneMean d w p i j (t,x)) =
    ∫ t in sampleTimes, ∫ x in sampleCenters, ∫ ω, w.S d p i j t x ω ∂p.Q
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  exact (integral_congr_ae (same_observation_ae d w p i j t x ht (Finset.mem_range.mp hj))).symm

theorem same_normalized_values {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : ℕ→Pair.{w} α γ) (i n : ℕ) :
    w.values d p i n =
      bracket (paperReadSum (p n).Q (p n).X (p n).Y (grid d w i) α γ w.H w.c₀ w.C₀ w.C₁ w.R) /
        (((grid d w i).J (massPower α γ):ℝ)*((grid d w i).q:ℝ)^d.b) := by
  obtain ⟨_,_,hη,_,_,hJ⟩ := grid_scalars d w i
  unfold Windows.values _root_.Unified.ManyLog.average
  rw [← same_sample_sum d w (p n) i,← hJ,← hη]
  have he : (grid d w i).η=((grid d w i).q:ℝ)^d.b := rfl
  rw [he,div_eq_mul_inv,mul_comm]

end Unified.DotTakeover.ManyLogProjection
#print axioms Unified.DotTakeover.ManyLogProjection.oneMean_data
#print axioms Unified.DotTakeover.ManyLogProjection.bracket_finite_sum
#print axioms Unified.DotTakeover.ManyLogProjection.same_sample_sum
#print axioms Unified.DotTakeover.ManyLogProjection.same_normalized_values

