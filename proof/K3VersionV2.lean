import SHEUnified.K3.LocalAbsorptionStability

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped ENNReal
open Unified.Theory12 Unified.Local19 Unified.Local19.AbsorptionSign

namespace SHEUnified.K3

variable {γ δ t ε M : ℝ} {f : AbsorptionSign.Test} {I J : Set ℝ}
  {A : Set (ℝ → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → ℝ → ℝ} {η : Ω → Source}


namespace Version

variable {U : Ω → Source}

def residual (δ γ : ℝ) (f : AbsorptionSign.Test) (g : Ω → ℝ → ℝ)
    (U : Ω → Source) (ω : Ω) (p : Plane) : ℝ :=
  U ω p - mild δ γ f (g ω) (U ω) p

theorem measurable_residual (δ γ : ℝ) (f : AbsorptionSign.Test)
    (mg : Measurable (Function.uncurry g)) (mz : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (residual δ γ f g U)) := by
  have mk : Measurable (fun p : Ω × Plane => K (δ*p.2.1) (g p.1) p.2.2) := by
    have k : Measurable (fun p : (Ω × Plane) × ℝ =>
        heatKernel (δ*p.1.2.1) (p.1.2.2-p.2) * g p.1.1 p.2) :=
      (mkern (by fun_prop) (by fun_prop)).mul
        (mg.comp (measurable_fst.fst.prodMk measurable_snd))
    exact k.stronglyMeasurable.integral_prod_right'.measurable
  have mc : Measurable (fun p : Ω × Plane =>
      convolution δ (sink γ f (U p.1)) p.2.1 p.2.2) := by
    have k : Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
        heatKernel (δ*(p.1.1.2.1-p.1.2)) (p.1.1.2.2-p.2) *
          (f p.2 * U p.1.1.1 (p.1.2,p.2) ^ γ)) :=
      (mkern (by fun_prop) (by fun_prop)).mul ((f.continuous.measurable.comp measurable_snd).mul
        ((mz.comp (show Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
          (p.1.1.1,p.1.2,p.2)) by fun_prop)).pow_const γ))
    have m : MeasurableSet {p : (Ω × Plane) × ℝ | p.2 ∈ Ioc 0 p.1.2.1} :=
      (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun p : (Ω × Plane) × ℝ => p.2) from measurable_snd)).inter
        (measurableSet_le measurable_snd measurable_fst.snd.fst)
    have b := k.stronglyMeasurable.integral_prod_right' (ν:=volume)
    have h := (b.indicator m).integral_prod_right' (ν:=volume) |>.measurable
    unfold convolution recent
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact h
  exact mz.sub (mk.sub mc)

theorem change_order {R : Ω → Source}
    (mr : Measurable (Function.uncurry R))
    (me : AEMeasurable (Function.uncurry η) (P.prod slab))
    (eqn : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict T, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x)) :
    ∀ᵐ t ∂volume.restrict T, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x) := by
  let F := me.mk (Function.uncurry η)
  have mf : Measurable F := me.measurable_mk
  have e : Function.uncurry R =ᵐ[P.prod slab] F := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mr mf)).mpr
    filter_upwards [eqn, Measure.ae_ae_of_ae_prod me.ae_eq_mk] with ω hω hF
    have m : Measurable (fun p : Plane => R ω p) := mr.comp (measurable_const.prodMk measurable_id)
    have n : Measurable (fun p : Plane => F (ω,p)) := mf.comp (measurable_const.prodMk measurable_id)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m n)).mpr
    filter_upwards [hω, Measure.ae_ae_of_ae_prod hF] with t ht hft
    filter_upwards [ht,hft] with x hx hfx
    exact hx.trans hfx
  have q : Function.uncurry R =ᵐ[P.prod slab] Function.uncurry η := e.trans me.ae_eq_mk.symm
  unfold slab at q
  rw [← Measure.prodAssoc_prod] at q
  have h : ∀ᵐ p ∂P.prod (volume.restrict T), ∀ᵐ x ∂volume,
      R p.1 (p.2,x) = η p.1 (p.2,x) :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map MeasurableEquiv.prodAssoc.measurable.aemeasurable q)
  rw [← Measure.prod_swap] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h)

theorem size_congr {R : Ω → Source}
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x)) :
    sizeAt P I R t = sizeAt P I η t := by
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hω] with x hx
  exact congrArg (fun z : ℝ => ‖z‖ₑ) hx

theorem threshold_of_noise_versions
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A) (a b : ℝ) (he : 0 < ε) :
    ∃ c d : ℝ, ∃ s > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (δ : ℝ) (_ : δ ∈ Ioc 0 s) (g : Ω → ℝ → ℝ) (U η : Ω → Source),
    (∀ᵐ ω ∂P, g ω ∈ A) → Measurable (Function.uncurry g) →
    Measurable (Function.uncurry U) →
    (AEMeasurable (Function.uncurry η) (P.prod slab) ∨
      (∀ᵐ t ∂volume.restrict T, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
        U ω (t,x) = mild δ γ f (g ω) (U ω) (t,x) + η ω (t,x))) →
    (∀ᵐ ω ∂P,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U ω (t,x)) ∧
      Integrable (sink γ f (U ω)) slab ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume,
        U ω (t,x) = mild δ γ f (g ω) (U ω) (t,x) + η ω (t,x)) ∧
      (∀ᵐ x ∂volume, U ω (1,x) = mild δ γ f (g ω) (U ω) (1,x) + η ω (1,x))) →
    sizeAt P (Icc a b) η 1 ≤ ENNReal.ofReal ρ →
    (∀ t ∈ T, sizeAt P (Icc c d) η t ≤ ENNReal.ofReal ρ) →
    (∀ᵐ ω ∂P, IntegrableOn (fun x => U ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g ω) x) (Icc a b)) ∧
    Integrable (fun ω => ∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) P ∧
    (∫ ω, (∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) ∂P) < ε := by
  obtain ⟨c,d,s,sp,ρ,rp,H⟩ := uniform_threshold hγ hf sf ha hc a b he
  refine ⟨c,d,s,sp,ρ,rp,?_⟩
  intro Ω _ P _ δ hδ g U η ag mg mu me raw one times
  let R := residual δ γ f g U
  have mr : Measurable (Function.uncurry R) := measurable_residual δ γ f mg mu
  have eqn : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict T, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x) := by
    rw [← show volume.restrict (Ioo (0:ℝ) 1) = volume.restrict T from
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [raw] with ω hω
    filter_upwards [hω.2.2.1] with t ht
    filter_upwards [ht] with x hx
    exact sub_eq_iff_eq_add'.mpr hx
  have term : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R ω (1,x) = η ω (1,x) := by
    filter_upwards [raw] with ω hω
    filter_upwards [hω.2.2.2] with x hx
    exact sub_eq_iff_eq_add'.mpr hx
  have flip : ∀ᵐ t ∂volume.restrict T, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x) := by
    rcases me with m | e
    · exact change_order mr m eqn
    · filter_upwards [e] with t ht
      filter_upwards [ht] with ω hω
      filter_upwards [hω] with x hx
      exact sub_eq_iff_eq_add'.mpr hx
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null (ae_iff.mp flip)
  let S := Nᶜ ∪ ({1} : Set ℝ)
  have mS : MeasurableSet S := mN.compl.union (measurableSet_singleton _)
  have s1 : (1:ℝ) ∈ S := Or.inr rfl
  have good : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), t ∈ S := by
    rw [show volume.restrict (Ioo (0:ℝ) 1) = volume.restrict T from
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (show ∀ᵐ t ∂volume.restrict T, t ∉ N from
      ae_iff.mpr (by simpa using zN)).mono fun _ ht => Or.inl ht
  let V : Ω → Source := fun ω p => S.indicator (fun _ => R ω p) p.1
  have mv : Measurable (Function.uncurry V) := by
    change Measurable (({p : Ω × Plane | p.2.1 ∈ S}).indicator (Function.uncurry R))
    exact mr.indicator (measurable_snd.fst mS)
  have vs (t : ℝ) (ht : t ∈ S) (ω : Ω) (x : ℝ) : V ω (t,x) = R ω (t,x) :=
    Set.indicator_of_mem ht _
  have eqSize (I : Set ℝ) (t : ℝ) (ht : t ∈ S) : sizeAt P I V t = sizeAt P I η t := by
    have q : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R ω (t,x) = η ω (t,x) := by
      rcases ht with ht | ht
      · exact of_not_not (fun h => ht (hN h))
      · change t = 1 at ht
        exact ht.symm ▸ term
    apply size_congr
    filter_upwards [q] with ω hω
    filter_upwards [hω] with x hx
    exact (vs t ht ω x).trans hx
  have m1 : Measurable (fun p : Ω × ℝ => U p.1 (1,p.2)) :=
    mu.comp (show Measurable (fun p : Ω × ℝ => (p.1,(1:ℝ),p.2)) by fun_prop)
  refine H Ω P δ hδ g U V ag mg m1 mv ?_ ?_ ?_
  · filter_upwards [raw] with ω hω
    refine ⟨hω.1,hω.2.1,?_,?_⟩
    · filter_upwards [good] with t ht
      exact ae_of_all _ fun x => by rw [vs t ht]; exact (sub_eq_iff_eq_add'.mp (show U ω (t,x) - mild δ γ f (g ω) (U ω) (t,x) = R ω (t,x) from rfl))
    · exact ae_of_all _ fun x => by rw [vs 1 s1]; exact (sub_eq_iff_eq_add'.mp (show U ω (1,x) - mild δ γ f (g ω) (U ω) (1,x) = R ω (1,x) from rfl))
  · rwa [eqSize _ _ s1]
  · intro t ht
    by_cases h : t ∈ S
    · rw [eqSize _ _ h]
      exact times t ht
    · simp [sizeAt,V,h]

#check threshold_of_noise_versions
#print axioms measurable_residual
#print axioms change_order
#print axioms size_congr
#print axioms threshold_of_noise_versions
end Version
end SHEUnified.K3
