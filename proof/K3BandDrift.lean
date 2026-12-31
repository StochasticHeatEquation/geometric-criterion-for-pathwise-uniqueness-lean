import K3Compensation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Unified.Stable
namespace SHEUnified.K3.Cut

def zone (a : Index) (δ u : ℝ) := {z : ℝ | 1 < invHeight a δ u * z}

theorem zone_integrable (a : Index) {δ u : ℝ} (hd : 0 < δ) (hu : 0 ≤ u) :
    IntegrableOn (fun z : ℝ => z) (zone a δ u) (marks a) := by
  have ap := sub_pos.mpr a.property.1
  have cp := coefficient_pos a
  rcases hu.eq_or_lt with h|hp
  · subst u
    simp [zone,invHeight,Real.zero_rpow (inv_pos.mpr ap).ne',show ¬ (1:ℝ) < 0 by norm_num]
  have p : 0 < invHeight a δ u := by unfold invHeight; positivity
  have eq : zone a δ u = Ioi (1 / invHeight a δ u) := by
    ext z
    change 1 < invHeight a δ u * z ↔ 1 / invHeight a δ u < z
    rw [div_lt_iff₀' p]
  rw [eq]
  exact large_first a (one_div_pos.mpr p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem zone_pair (a : Index) {δ u : ℝ} (hd : 0 < δ) (hu : 0 ≤ u) (v : E) :
    let G := (zone a δ u).indicator (fun z : ℝ => z • v)
    Integrable G (marks a) ∧ (∫ z, G z ∂marks a) = (u/δ) • v ∧
      (∫ z, ‖G z‖ ∂marks a) = ‖(u/δ) • v‖ := by
  have m : MeasurableSet (zone a δ u) :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  intro G
  refine ⟨(integrable_indicator_iff m).mpr ((zone_integrable a hd hu).smul_const v),?_,?_⟩
  · unfold G
    rw [integral_indicator m,integral_smul_const]
    exact congrArg (fun c : ℝ => c • v) (balance a hd hu)
  · have eq : (∫ z, ‖G z‖ ∂marks a) =
        ∫ z in zone a δ u, z * ‖v‖ ∂marks a := by
      rw [← integral_indicator m]
      apply integral_congr_ae
      have p : ∀ᵐ z ∂marks a, 0 < z := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (marks_nonpositive a)] with z hz
        exact lt_of_not_ge hz
      filter_upwards [p] with z hz
      by_cases h : z ∈ zone a δ u <;> simp [G,h,norm_smul,Real.norm_of_nonneg hz.le]
    rw [eq,integral_mul_const,norm_smul,Real.norm_of_nonneg (div_nonneg hu hd.le)]
    exact congrArg (fun c : ℝ => c * ‖v‖) (balance a hd hu)

abbrev base (b d : ℝ≥0) : Measure (ℝ≥0 × ℝ) :=
  (time.restrict (Ioc b (b+d))).prod volume

theorem band_compensator (a : Index) (b d : ℝ≥0) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x)
    (H : ℝ≥0 × ℝ → E) (mh : Measurable H)
    (ih : Integrable (fun p => (f p.2 / (d:ℝ)) • H p) (base b d)) :
    let B := remove a b d hd hf sf nf
    let Z := fun p : Point => p.2.2 • H (p.1,p.2.1)
    IntegrableOn Z B.carrier (intensity a) ∧
      (∫ p in B.carrier, Z p ∂intensity a) =
        ∫ p, (f p.2 / (d:ℝ)) • H p ∂base b d := by
  intro B Z
  let μ := time.restrict (Ioc b (b+d))
  let L := band a d f
  let Y := fun p : Point => (univ ×ˢ L : Set Point).indicator Z p
  have ml := (band_data a (NNReal.coe_pos.mpr hd) hf sf nf).1
  have m : MeasurableSet (univ ×ˢ L : Set Point) := MeasurableSet.univ.prod ml
  have my : Measurable Y := (measurable_snd.snd.smul
    (mh.comp (measurable_fst.prodMk measurable_snd.fst))).indicator m
  let A : ((ℝ≥0 × ℝ) × ℝ) ≃ᵐ Point := MeasurableEquiv.prodAssoc
  let G := Y ∘ A
  have mg : Measurable G := my.comp A.measurable
  have eq (p : ℝ≥0 × ℝ) : (fun z => G (p,z)) =
      (zone a d (f p.2)).indicator (fun z : ℝ => z • H p) := by
    funext z
    change ((univ ×ˢ L : Set Point).indicator Z) (p.1,p.2,z) = _
    simp only [Set.indicator,mem_prod,mem_univ,true_and,L,band,zone,mem_ofPred_eq,Z]
    rfl
  have hz (p : ℝ≥0 × ℝ) :
      Integrable (fun z => G (p,z)) (marks a) ∧
      (∫ z, G (p,z) ∂marks a) = (f p.2 / (d:ℝ)) • H p ∧
      (∫ z, ‖G (p,z)‖ ∂marks a) = ‖(f p.2 / (d:ℝ)) • H p‖ := by
    simp_rw [show ∀ z, G (p,z) = (zone a d (f p.2)).indicator (fun z : ℝ => z • H p) z from congrFun (eq p)]
    exact zone_pair a (NNReal.coe_pos.mpr hd) (nf _) (H p)
  have ig : Integrable G ((base b d).prod (marks a)) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ fun p => (hz p).1,ih.norm.congr (ae_of_all _ fun p => (hz p).2.2.symm)⟩
  have hp := measurePreserving_prodAssoc μ (volume : Measure ℝ) (marks a)
  have iy : Integrable Y (μ.prod (volume.prod (marks a))) :=
    (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp ig
  have e : (intensity a).restrict B.carrier =
      (μ.prod (volume.prod (marks a))).restrict (univ ×ˢ L) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    change (time.prod (volume.prod (marks a))).restrict (Ioc b (b+d) ×ˢ L) = _
    rw [← Measure.prod_restrict]
  unfold IntegrableOn
  rw [e,← integral_indicator m,← hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding]
  refine ⟨(integrable_indicator_iff m).mp iy,?_⟩
  change (∫ p, G p ∂(base b d).prod (marks a)) = _
  rw [integral_prod _ ig]
  exact integral_congr_ae (ae_of_all _ fun p => (hz p).2.1)

#print axioms zone_integrable
#print axioms zone_pair
#print axioms band_compensator
end SHEUnified.K3.Cut