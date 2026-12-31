import DS5GateEnergy09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open Unified.Theory15.AfterCut (slab region measurable_region slab_eq)
open scoped BoundedContinuousFunction

theorem signed_left {α : ℝ} (l : Shift.RandomPaths P G α g X u)
    (r : Shift.RandomPaths P G α g Y v) : LeftDensity P Y X (diff u v) := by
  filter_upwards [Measure.ae_ae_of_ae_prod l.leftDensity,Measure.ae_ae_of_ae_prod r.leftDensity]
    with z hl hr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hl,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hr] with s h₁ h₂ φ
  have proj (w : Paths.Field Ω) (p : Paths.PredictableField G.predictable w) :
      Measurable (w s.toNNReal z) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
    have h : Measurable (fun x : (ℝ≥0 × Ω) × ℝ => w x.1.1 x.1.2 x.2) := p
    have i : Measurable (fun y : ℝ => ((s.toNNReal,z),y)) :=
      measurable_const.prodMk measurable_id
    exact h.comp i
  have mu := proj u l.predictable
  have mv := proj v r.predictable
  have hu := φ.integrable ((Function.leftLim (fun t => X t z) s.toNNReal).toMeasure)
  have hv := φ.integrable ((Function.leftLim (fun t => Y t z) s.toNNReal).toMeasure)
  rw [h₁,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul mu] at hu
  rw [h₂,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul mv] at hv
  rw [pair,pair,h₂,h₁,Paths.densityMeasure,Paths.densityMeasure,
    integral_withDensity_eq_integral_smul mv,integral_withDensity_eq_integral_smul mu,
    ← integral_sub hv hu]
  apply integral_congr_ae
  filter_upwards with y
  simp [diff,NNReal.smul_def,sub_mul,mul_comm]

theorem slab_one : slab 0 1 = Clock.spaceTime 1 := by
  rw [slab_eq,Clock.spaceTime,NNReal.coe_zero]

theorem heat_dual (S : FiniteMeasure (ℝ≥0 × ℝ))
    (hs : ∀ᵐ q ∂S.toMeasure, 0 < q.1) (D : Mild.Source) :
    inner ℝ (Conv.test D) (∫ q, Conv.atom 1 q.1 q.2 ∂S.toMeasure) =
      ∫ q, D.potential 1 q ∂S.toMeasure := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd 1
  have hi : Integrable (fun q => Conv.atom 1 q.1 q.2) S.toMeasure :=
    (integrable_const C).mono' (Conv.continuous_atom 1).aestronglyMeasurable
      (ae_of_all _ fun q => hC q.1 q.2)
  rw [← integral_inner hi]
  exact integral_congr_ae (hs.mono fun q h => Conv.atom_pair D _ _ _ h)

theorem separate_one {d : Ω → ℝ × ℝ → ℝ} {k : Ω → Conv.Space}
    (hm : ∀ᵐ z ∂P, MemLp (d z) 2 (slab 0 1))
    (he : ∀ D : Mild.Source, ∀ᵐ z ∂P,
      (∫ x, D.g x * d z x ∂slab 0 1) = inner ℝ (Conv.test D) (k z)) :
    ∀ᵐ z ∂P, d z =ᵐ[Clock.spaceTime 1] k z := by
  have hs := measurable_region 0 1
  have hi : ∀ᵐ z ∂P, LocallyIntegrable ((region 0 1).indicator (d z)) volume :=
    hm.mono fun _ hw => ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hw).locallyIntegrable (by norm_num)
  have hj : ∀ᵐ z ∂P, LocallyIntegrable (k z) volume :=
    .of_forall fun z => (Lp.memLp (k z)).locallyIntegrable (by norm_num)
  have hid := Conv.separate (f:=fun z => (region 0 1).indicator (d z))
    (k:=fun z => ⇑(k z)) hi hj (fun D => by
      filter_upwards [he D] with z hz
      simp only [← indicator_mul_right]
      rw [integral_indicator hs,hz,Conv.test_pair])
  rw [← slab_one]
  filter_upwards [hid] with z hz
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem hs] with x hx h
  simpa only [indicator_of_mem h] using hx

#print axioms signed_left
#print axioms slab_one
#print axioms heat_dual
#print axioms separate_one
end DS5.Gate09
