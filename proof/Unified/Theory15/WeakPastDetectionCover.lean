import Unified.Theory15.WeakPastDetectionHits
import Unified.Theory14.WeakBoundaryHitScaling
import Unified.Theory11.SpectralWeights
import Unified.Local17.LatePhysical
import Unified.Local17.Drop32

/-! The auxiliary solution starts at the Dirac mass at zero. It is used
only to prove a statement about its actual transition family. Neither the
start nor the terminal time of the target dyadic measure is restricted. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
universe v
variable {K : Law} {α γ b : ℝ}

theorem weighted_translated_origin (x : ℝ) :
    wide (Theory11.SpectralCover.translated x) ≤ heatKernel 128 0 ^ (1/4 : ℝ) := by
  let ν := Theory11.SpectralCover.translated x
  have hn : ν ≠ 0 := Theory11.SpectralCover.translated_ne x
  refine le_trans (le_of_eq ?_) (Theory11.SpectralCover.translated_weight x)
  change wide ν = Theory11.SpectralCover.fullWeight ν
  rw [← restore_V,Theory11.SpectralCover.fullWeight,dite_eq_left hn]
  exact restoreZero_val V ⟨ν,hn⟩

theorem read_unit_hit_bound {k s C : ℝ} (hs : 0 < s)
    (law : ∀ μ, heatRead K s μ)
    (upper : ∀ μ, CriticalGeometry.unitHit K μ ≤ C * wide μ) (μ : FM) :
    readQ K focus k s (CriticalGeometry.unitHit K) μ ≤ C * readQ K focus k s wide μ := by
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  have mh := CriticalGeometry.unitHitMeas K
  have hn (ν : FM) : 0 ≤ CriticalGeometry.unitHit K ν := by
    rw [Theory11.SpectralCover.ordered_unit_hit,HOne]
    exact measureReal_nonneg
  have int := (wide_integrable hs μ (law μ) k).const_mul C
  have hi : Integrable (CriticalGeometry.unitHit K) (full K k s μ) :=
    int.mono_nonneg mh.aestronglyMeasurable (ae_of_all _ hn) (ae_of_all _ upper)
  rw [← full_read mh,← full_read mw,act,act,← integral_const_mul]
  exact integral_mono hi int upper

theorem boundary_origin_witness (actual : actualLaw.{v} K α γ) :
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
      (X : Paths.Process Ω) (u : Paths.Field Ω),
      Theory14.BoundarySolution P F K α γ (Theory11.SpectralCover.translated 0) X u := by
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,P,pr,F,rc,ic,W,X,u,h⟩ :=
      ex _ (Theory11.SpectralCover.translated_ne 0)
    exact ⟨Ω,m,P,pr,F,rc,ic,X,u,Or.inl ⟨W,h.weakSolution,rfl,rfl⟩⟩
  · obtain ⟨Ω,m,P,pr,F,rc,ic,N,X,u,h⟩ :=
      ex _ (Theory11.SpectralCover.translated_ne 0)
    exact ⟨Ω,m,P,pr,F,rc,ic,X,u,Or.inr ⟨a,N,h.weakSolution,rfl,rfl⟩⟩

set_option maxHeartbeats 2200000 in
/-- A real positive-probability event covered at every geometric scale.
The kernel in the bound and the kernel of the auxiliary path coincide. -/
theorem actual_boundary_cover (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Set Ω) (A : ∀ n, Fin (Theory11.SpectralCover.number b n) → Set Ω) (C : ℝ),
      0 < C ∧ 0 < P.real H ∧ (∀ n, H ⊆ ⋃ i, A n i) ∧
      (∀ n, (Theory11.SpectralCover.number b n : ℝ) ≤ C * (b ^ (1/2 : ℝ))⁻¹ ^ n) ∧
      (∀ n i, P.real (A n i) ≤ C * readQ K focus (powerIndex α γ) (b^n) wide
        (Theory11.SpectralCover.start b n i)) ∧
      ∀ n i, wide (Theory11.SpectralCover.start b n i) ≤ heatKernel 128 0 ^ (1/4 : ℝ) := by
  obtain ⟨Ω,m,P,pr,F,rc,ic,X,u,sol⟩ := boundary_origin_witness actual
  let k := powerIndex α γ
  let Γ := Theory14.canonicalBoundary X 1
  let H := CriticalGeometry.ballHit Γ 0 1
  let A := fun n (i : Fin (Theory11.SpectralCover.number b n)) =>
    Theory11.SpectralCover.hit Γ (Theory11.SpectralCover.window b n i)
  obtain ⟨C,hc,est⟩ := Theory15.geometry_hit_estimates actual
  obtain ⟨starts,unit,_⟩ := actual_states actual
  have ini (ν : FM) : K 0 ν = Measure.dirac ν := (unit ν).1
  have formula (x s : ℝ) (hs : 0 < s) (le : s ≤ 1) :
      P.real (CriticalGeometry.ballHit Γ x (Real.sqrt s)) =
        readQ K focus k s (CriticalGeometry.unitHit K) (Theory11.SpectralCover.translated x) := by
    have e := Theory14.weak_boundary_hit_scaling sol (Theory11.SpectralCover.translated_ne 0)
      zero_lt_one x (Real.sqrt s) (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt le)
    have f : CriticalGeometry.focus 1 k x (Theory11.SpectralCover.translated 0) =
        Theory11.SpectralCover.translated x := translated_focus k x
    rw [Real.sq_sqrt hs.le,div_one] at e
    change _ = CriticalGeometry.unitQ K k s (CriticalGeometry.unitHit K)
      (CriticalGeometry.focus 1 k x (Theory11.SpectralCover.translated 0)) at e
    rw [f] at e
    exact e
  have ph : 0 < P.real H := by
    have e := formula 0 1 zero_lt_one le_rfl
    rw [Real.sqrt_one] at e
    simp only [readQ,sub_self,Real.toNNReal_zero,ini,focus_one] at e
    rw [integral_dirac' _ _ (CriticalGeometry.unitHitMeas K).stronglyMeasurable] at e
    exact (positive_state (A := CriticalGeometry.unitHit K) est.2.2
      ⟨_,Theory11.SpectralCover.translated_ne 0⟩).trans_eq e.symm
  refine ⟨Ω,m,P,pr,H,A,max 4 C,hc.trans_le (le_max_right _ _),ph,?_,
    Theory11.SpectralCover.num_common hb C,?_,fun n i => weighted_translated_origin _⟩
  · intro n w hw
    apply Theory11.SpectralCover.cover hb.1 Γ n
    obtain ⟨y,hy,hu⟩ := hw
    refine ⟨y,hy,?_⟩
    simpa only [zero_sub,zero_add] using Ioo_subset_Icc_self hu
  · intro n i
    have hs := pow_pos hb.1 n
    have le : b ^ n ≤ 1 := pow_le_one₀ hb.1.le hb.2.le
    apply Theory11.SpectralCover.event_common hc measureReal_nonneg
    exact (formula (Theory11.SpectralCover.center b n i) _ hs le).trans_le
      (read_unit_hit_bound (k := k) hs (fun ν => (starts ν).heat _ ⟨hs,le⟩)
        est.2.1 _)

set_option maxHeartbeats 2200000 in
/-- Actual radius and a discrete eigenfunction. The only remaining
spectral inputs for this step are local survival and test smoothing. -/
theorem boundary_discrete_spectrum (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have access := SHEUnified.ZoomHits.event_access actual b ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  obtain ⟨Ω,m,P,pr,H,A,C,hc,ph,cover,num,events,weights⟩ := actual_boundary_cover actual bi
  obtain ⟨rad,range,expo,eq,⟨F,lim,pos,_⟩,_⟩ :=
    actual_spectral actual (tail b bi) (actual_scaling actual) hb surv sm access
      (N := Theory11.SpectralCover.number b) (A := A) (x := Theory11.SpectralCover.start b)
      hc Theory11.SpectralCover.weight_top_pos ph cover num events weights
  exact ⟨rad,range,expo,eq,F,lim,pos⟩

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.weighted_translated_origin
#print axioms Unified.Local17.Physical.weighted_translated_origin
#check @Unified.Local17.Physical.read_unit_hit_bound
#print axioms Unified.Local17.Physical.read_unit_hit_bound
#check @Unified.Local17.Physical.boundary_origin_witness
#print axioms Unified.Local17.Physical.boundary_origin_witness
#check @Unified.Local17.Physical.actual_boundary_cover
#print axioms Unified.Local17.Physical.actual_boundary_cover
#check @Unified.Local17.Physical.boundary_discrete_spectrum
#print axioms Unified.Local17.Physical.boundary_discrete_spectrum
