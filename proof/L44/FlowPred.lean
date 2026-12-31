import L44.Average

/-! The physical density itself is only jointly measurable and adapted.
For fixed source time s its contribution is predictable because the
heat kernel column vanishes before and at s. Average these columns
before selecting a version. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K : ℝ × ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry K))


open Unified.Theory10.Window (slab slab_meas lag)

omit [IsProbabilityMeasure P] in
theorem past_value {s : ℝ≥0} {x : Ω → ℝ} (hx : Measurable[F s] x) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => if s < z.1 then x z.2 else 0) := by
  intro A hA
  by_cases h : (0:ℝ) ∈ A
  · have he : (fun z : ℝ≥0 × Ω => if s < z.1 then x z.2 else 0) ⁻¹' A =
        (Ioi s ×ˢ (x ⁻¹' Aᶜ))ᶜ := by
      ext p
      by_cases e : s < p.1 <;> simp [e,h]
    rw [he]
    exact (measurableSet_predictable_Ioi_prod (hx hA.compl)).compl
  have he : (fun z : ℝ≥0 × Ω => if s < z.1 then x z.2 else 0) ⁻¹' A =
      Ioi s ×ˢ (x ⁻¹' A) := by
    ext p
    by_cases e : s < p.1 <;> simp [e,h]
  rw [he]
  exact measurableSet_predictable_Ioi_prod (hx hA)

abbrev Sample (Ω : Type*) := (ℝ≥0 × Ω) × ℝ

def place (p : Ω × ℝ × ℝ) : Sample Ω := ((p.2.1.toNNReal,p.1),p.2.2)

omit [IsProbabilityMeasure P] in
theorem place_meas : Measurable (place (Ω := Ω)) :=
  ((measurable_real_toNNReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk measurable_snd.snd

def integrand (K : ℝ × ℝ → ℝ → ℝ) (T : ℝ≥0) (q : Emission Ω)
    (r : Sample Ω × ℝ≥0 × ℝ) :=
  q (r.1.1.2,r.2) * slab K T r.2 (r.1.1.1,r.1.2)

include hk in
omit [IsProbabilityMeasure P] in
theorem integrand_meas (hq : Measurable q) (T : ℝ≥0) : Measurable (integrand K T q) :=
  (hq.comp (measurable_fst.fst.snd.prodMk measurable_snd)).mul
    ((slab_meas hk T).comp (measurable_snd.prodMk
      ((measurable_coe_nnreal_real.comp measurable_fst.fst.fst).prodMk measurable_fst.snd)))

include hk in
omit [IsProbabilityMeasure P] in
theorem integrand_pred (hq : Density F P T q) :
    ∀ᵐ z ∂box T univ, Measurable[F.predictable.prod inferInstance]
      (fun p : Sample Ω => integrand K T q (p,z)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  have ht : Measurable (fun p : Sample Ω => (p.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((Picard.predictable_time (F := F)).comp measurable_fst)
  have h : Measurable (fun p : Sample Ω =>
      (if z.1 < p.1.1 then q (p.1.2,z) else 0) * slab K T z (p.1.1,p.2)) :=
    ((past_value (hq.known z.1 hz.1.2 z.2)).comp measurable_fst).mul
      ((slab_meas hk T).comp (measurable_const.prodMk (ht.prodMk measurable_snd)))
  convert h using 1
  funext p
  by_cases e : z.1 < p.1.1
  · simp only [integrand,ite_eq_left e]
  simp [integrand,slab,e]

def averaged (K : ℝ × ℝ → ℝ → ℝ) (T : ℝ≥0) (q : Emission Ω)
    (ω : Ω) (p : ℝ × ℝ) := ∫ z, q (ω,z) * slab K T z p ∂box T univ

include hk in
theorem averaged_pred (hq : Density F P T q) :
    ∃ g, PredictableField F g ∧
      ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] averaged K T q ω := by
  let : SigmaFinite (Clock.spaceTime T) := by rw [spaceTime_eq]; infer_instance
  let : SigmaFinite (box T univ) := box_sigma T univ
  let μ := (P.prod (Clock.spaceTime T)).map place
  obtain ⟨ν,hν,hac,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨Y,hY,he⟩ := real_version (P := ν)
    (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl)
    (integrand_meas hk hq.meas T) (integrand_pred hk hq)
  refine ⟨fun t ω x => Y ((t,ω),x),hY,?_⟩
  have h := ae_of_ae_map (place_meas (Ω := Ω)).aemeasurable (hac.ae_le he)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  have ht : ∀ᵐ p ∂Clock.spaceTime T, 0 < p.1 := by
    rw [spaceTime_eq]
    exact (ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)).mono fun _ hp => hp.1
  filter_upwards [hω,ht] with p ep hp
  refine ep.symm.trans ?_
  simp only [integrand,place,Real.coe_toNNReal _ hp.le,averaged,Prod.mk.eta]

end Unified.DotTakeover.L44
