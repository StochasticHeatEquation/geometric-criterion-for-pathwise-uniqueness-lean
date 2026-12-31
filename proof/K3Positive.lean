import K3Real
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped ENNReal
open Unified.Local19 Unified.Local19.AbsorptionSign
namespace SHEUnified.K3.Version
variable {δ γ t : ℝ} {a : Source} {Ω : Type*} [MeasurableSpace Ω]

def heatMass (s : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heatKernel s (x-y) * g y)

def driftMass (δ : ℝ) (a : Source) (t x : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, (Ioo (0:ℝ) t).indicator
    (fun r => heatMass (δ*(t-r)) (row a r) x) v

theorem mass_id {g : ℝ → ℝ} (ig : Integrable g) (ng : 0 ≤ᵐ[volume] g) (s x : ℝ) :
    heatMass s g x = ENNReal.ofReal (K s g x) := by
  have p : 0 ≤ᵐ[volume] (fun y => heatKernel s (x-y) * g y) := by
    filter_upwards [ng] with y h using mul_nonneg (heatKernel_nonneg _ _) h
  exact (ofReal_integral_eq_lintegral_ofReal (K_int ig s x) p).symm

theorem drift_joint {A : Ω → Source} (ma : Measurable (Function.uncurry A)) (δ : ℝ) :
    Measurable (fun p : Ω × Plane => driftMass δ (A p.1) p.2.1 p.2.2) := by
  have k : Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
      heatKernel (δ*(p.1.1.2.1-p.1.2)) (p.1.1.2.2-p.2) * A p.1.1.1 (p.1.2,p.2)) :=
    (mkern (by fun_prop) (by fun_prop)).mul
      (ma.comp (show Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
        (p.1.1.1,p.1.2,p.2)) by fun_prop))
  have m : MeasurableSet {p : (Ω × Plane) × ℝ | p.2 ∈ Ioo 0 p.1.2.1} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ)))
      (show Measurable (fun p : (Ω × Plane) × ℝ => p.2) from measurable_snd)).inter
      (measurableSet_lt measurable_snd measurable_fst.snd.fst)
  have q := (k.ennreal_ofReal.lintegral_prod_right' (ν:=volume)).indicator m
  have eq : (fun p : Ω × Plane => driftMass δ (A p.1) p.2.1 p.2.2) =
      (fun p : Ω × Plane => ∫⁻ v, {z : (Ω × Plane) × ℝ | z.2 ∈ Ioo 0 z.1.2.1}.indicator
        (fun z => heatMass (δ*(z.1.2.1-z.2)) (row (A z.1.1) z.2) z.1.2.2) (p,v)) := by
    funext p
    apply lintegral_congr_ae
    filter_upwards with v
    by_cases h : v ∈ Ioo (0:ℝ) p.2.1 <;> simp only [Set.indicator,Set.mem_setOf_eq,h,if_true,if_false,not_false_eq_true] <;> split_ifs <;> first | rfl | contradiction
  rw [eq]
  exact q.lintegral_prod_right' (ν:=volume)

theorem drift_finite (hd : 0 < δ) (ht : t ∈ T) (ia : Integrable a slab)
    (na : 0 ≤ᵐ[slab] a) :
    ∀ᵐ x ∂volume, driftMass δ a t x ≠ ∞ ∧
      (driftMass δ a t x).toReal = convolution δ a t x := by
  have sub : volume.restrict (Ioc (0:ℝ) t) ≤ volume.restrict T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have rows0 : ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) t), 0 ≤ᵐ[volume] row a v :=
    ae_mono sub (Measure.ae_ae_of_ae_prod na)
  filter_upwards [time_int hd ia ht] with x ix
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) t)] (fun v => mat δ a t (v,x)) := by
    filter_upwards [rows0] with v hv
    apply integral_nonneg_of_ae
    filter_upwards [hv] with y hy using mul_nonneg (heatKernel_nonneg _ _) hy
  have eq : driftMass δ a t x = ENNReal.ofReal (convolution δ a t x) := by
    rw [driftMass,lintegral_indicator measurableSet_Ioo,restrict_Ioo_eq_restrict_Ioc,
      convolution,recent,ofReal_integral_eq_lintegral_ofReal ix hp]
    apply lintegral_congr_ae
    filter_upwards [ae_mono sub ia.prod_right_ae,rows0] with v iv hv
    exact mass_id (g:=row a v) iv hv _ _
  have fin : driftMass δ a t x ≠ ∞ := by rw [eq]; exact ENNReal.ofReal_ne_top
  refine ⟨fin,?_⟩
  rw [eq,ENNReal.toReal_ofReal (show 0 ≤ convolution δ a t x from integral_nonneg_of_ae hp)]

def positiveResidual (δ γ : ℝ) (f : AbsorptionSign.Test) (g : Ω → ℝ → ℝ)
    (U : Ω → Source) (ω : Ω) (p : Plane) :=
  U ω p - (K (δ*p.1) (g ω) p.2 - (driftMass δ (sink γ f (U ω)) p.1 p.2).toReal)

variable {f : AbsorptionSign.Test} {g : Ω → ℝ → ℝ} {U η : Ω → Source}

theorem positive_joint (mg : Measurable (Function.uncurry g))
    (mu : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (positiveResidual δ γ f g U)) := by
  have k : Measurable (fun p : (Ω × Plane) × ℝ =>
      heatKernel (δ*p.1.2.1) (p.1.2.2-p.2) * g p.1.1 p.2) :=
    (mkern (by fun_prop) (by fun_prop)).mul
      (mg.comp (measurable_fst.fst.prodMk measurable_snd))
  have ma : Measurable (Function.uncurry (fun ω => sink γ f (U ω))) :=
    (f.continuous.measurable.comp measurable_snd.snd).mul (mu.pow_const γ)
  exact mu.sub (k.stronglyMeasurable.integral_prod_right'.measurable.sub
    (drift_joint ma δ).ennreal_toReal)

theorem positive_size {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < δ) (ht : t ∈ T)
    (mg : Measurable (Function.uncurry g)) (mu : Measurable (Function.uncurry U))
    (ma : ∀ᵐ ω ∂P, Integrable (sink γ f (U ω)) slab ∧ 0 ≤ᵐ[slab] sink γ f (U ω))
    (me : Measurable (fun p : Ω × ℝ => η p.1 (t,p.2)))
    (eqn : ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
      U ω (t,x) = mild δ γ f (g ω) (U ω) (t,x) + η ω (t,x)) (I : Set ℝ) :
    sizeAt P I (positiveResidual δ γ f g U) t = sizeAt P I η t := by
  refine Eq.trans ?_ (scalar_section_size (I:=I) mg mu me eqn)
  apply size_congr
  filter_upwards [ma] with ω h
  filter_upwards [drift_finite hd ht h.1 h.2] with x hx
  simp only [positiveResidual,residual,mild,hx.2]

#print axioms mass_id
#print axioms drift_joint
#print axioms drift_finite
#print axioms positive_joint
#print axioms positive_size
end SHEUnified.K3.Version