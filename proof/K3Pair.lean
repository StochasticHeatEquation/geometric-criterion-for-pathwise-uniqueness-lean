import K3AppScalar
import Unified.DotTakeover.Group13AbsorbingJoint

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
namespace SHEUnified.K3.Pair

variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem terminal_white (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (Z : WhiteNoise P F)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Fin 2 → Paths.Field Ω) (η : Fin 2 → ℝ → Ω → ℝ → ℝ)
      (U : Fin 2 → Ω → Source)
      (hu : ∀ i, Paths.PredictableField F.predictable (u i)),
      (∀ i, Measurable[(F 0).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, (∀ᵐ w ∂P, g i w ∈ A)) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power (u i) (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ (u i)) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred (hu i) T γ) hf M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g i w) c (u i) w (M T w)))) →
      (∀ i, (∀ t > 0, Measurable (Function.uncurry (η i t)))) →
      (∀ i, (∀ t : ℝ, 0 < t → ∀ x, ∃ (hL : ∀ᵐ w ∂P, clock 2 0 t.toNNReal (pole t.toNNReal x γ (u i)) w ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
          Walsh Z b (pole_pred (hu i) t.toNNReal x γ) hL L ∧
          (fun w => η i t w x) =ᵐ[P] L t.toNNReal)) →
      (∀ i, Measurable (Function.uncurry (U i))) →
      (∀ i, (∀ᵐ ω ∂P,
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U i ω (t,x)) ∧
        Integrable (sink γ f (U i ω)) slab)) →
      (∀ i, (∀ t ∈ T, ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
        U i ω (t,x) = mild δ γ f (g i ω) (U i ω) (t,x) + η i (δ*t) ω x)) →
    ∀ i, (∀ᵐ ω ∂P, IntegrableOn (fun x => U i ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) P ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂P) < ε := by
  have hg : γ ∈ Ioo (0:ℝ) 1 := ⟨by linarith,hg'⟩
  obtain ⟨d,e,s,sp,ρ,rp,H⟩ := Version.apply_corrected hg hf sf ha hc x₀ x₁ he
  obtain ⟨B,_,ht,hb⟩ := compact_white (I:=Icc x₀ x₁) isCompact_Icc M hl hg'
  obtain ⟨C,_,jt,jb⟩ := compact_white (I:=Icc d e) isCompact_Icc M hl hg'
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 s ∧ δ ∈ Ioc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sp),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with δ h h₁ h₂
    exact ⟨⟨h,le_of_lt h₁⟩,⟨h,le_of_lt h₂⟩⟩
  have pr := ENNReal.ofReal_pos.mpr rp
  filter_upwards [small,ht.eventually (gt_mem_nhds pr),jt.eventually (gt_mem_nhds pr)]
    with δ hd hB hC
  intro Ω m P _ F _ _ Z ι _ b g c u η U hu h0 ag cn hs me hv mu raw eqn i
  have hi := (ag i).mono fun w hw => ha (g i w) hw
  have first := hb P F Z b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have all := jb P F Z b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have mg : Measurable (Function.uncurry (g i)) :=
    (h0 i).mono (MeasurableSpace.prod_mono (F.le 0) le_rfl) le_rfl
  let E : Ω → Source := fun ω p => η i (δ*p.1) ω p.2
  have tmem (t : ℝ) (ht : t ∈ T) : δ*t ∈ Ioc 0 δ :=
    ⟨mul_pos hd.1.1 ht.1,mul_le_of_le_one_right hd.1.1.le ht.2⟩
  refine H Ω P δ hd.1 (g i) (U i) E (ag i) mg (mu i) (raw i) (fun t ht => me i _ (tmem t ht).1) (eqn i) ?_ ?_
  · refine le_trans ?_ (first.trans (le_of_lt hB))
    exact le_iSup₂_of_le (δ*1) (tmem 1 ⟨zero_lt_one,le_rfl⟩) le_rfl
  · intro t ht
    refine le_trans ?_ (all.trans (le_of_lt hC))
    exact le_iSup₂_of_le (δ*t) (tmem t ht) le_rfl

#check terminal_white
#print axioms terminal_white

theorem terminal_jump {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (S : Set Point) (hS : MeasurableSet S)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Fin 2 → Paths.Field Ω) (η : Fin 2 → ℝ → Ω → ℝ → ℝ)
      (U : Fin 2 → Ω → Source)
      (hu : ∀ i, Paths.PredictableField F.predictable (u i)),
      (∀ i, Measurable[(F 0).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, (∀ᵐ w ∂P, g i w ∈ A)) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power (u i) (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (M : ℝ≥0 → Ω → Conv.Space),
          Jump Conv.basis D (Conv.integrand T γ (u i)) 0 T S M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g i w) c (u i) w (M T w)))) →
      (∀ i, (∀ t > 0, Measurable (Function.uncurry (η i t)))) →
      (∀ i, (∀ t : ℝ, 0 < t → ∀ x, ∃ (L : ℝ≥0 → Ω → ℝ),
          Jump b D (pole t.toNNReal x γ (u i)) 0 t.toNNReal S L ∧
          (fun w => η i t w x) =ᵐ[P] L t.toNNReal)) →
      (∀ i, Measurable (Function.uncurry (U i))) →
      (∀ i, (∀ᵐ ω ∂P,
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U i ω (t,x)) ∧
        Integrable (sink γ f (U i ω)) slab)) →
      (∀ i, (∀ t ∈ T, ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
        U i ω (t,x) = mild δ γ f (g i ω) (U i ω) (t,x) + η i (δ*t) ω x)) →
    ∀ i, (∀ᵐ ω ∂P, IntegrableOn (fun x => U i ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) P ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂P) < ε := by
  have hg : γ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (one_div_pos.mpr (lt_trans zero_lt_one a.property.1)) hl,hg'⟩
  obtain ⟨d,e,s,sp,ρ,rp,H⟩ := Version.apply_corrected hg hf sf ha hc x₀ x₁ he
  obtain ⟨B,_,ht,hb⟩ := compact_jump (I:=Icc x₀ x₁) isCompact_Icc M hl hg'
  obtain ⟨C,_,jt,jb⟩ := compact_jump (I:=Icc d e) isCompact_Icc M hl hg'
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 s ∧ δ ∈ Ioc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sp),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with δ h h₁ h₂
    exact ⟨⟨h,le_of_lt h₁⟩,⟨h,le_of_lt h₂⟩⟩
  have pr := ENNReal.ofReal_pos.mpr rp
  filter_upwards [small,ht.eventually (gt_mem_nhds pr),jt.eventually (gt_mem_nhds pr)]
    with δ hd hB hC
  intro Ω m P _ F _ _ D S hS ι _ b g c u η U hu h0 ag cn hs me hv mu raw eqn i
  have hi := (ag i).mono fun w hw => ha (g i w) hw
  have first := hb P F D S hS b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have all := jb P F D S hS b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have mg : Measurable (Function.uncurry (g i)) :=
    (h0 i).mono (MeasurableSpace.prod_mono (F.le 0) le_rfl) le_rfl
  let E : Ω → Source := fun ω p => η i (δ*p.1) ω p.2
  have tmem (t : ℝ) (ht : t ∈ T) : δ*t ∈ Ioc 0 δ :=
    ⟨mul_pos hd.1.1 ht.1,mul_le_of_le_one_right hd.1.1.le ht.2⟩
  refine H Ω P δ hd.1 (g i) (U i) E (ag i) mg (mu i) (raw i) (fun t ht => me i _ (tmem t ht).1) (eqn i) ?_ ?_
  · refine le_trans ?_ (first.trans (le_of_lt hB))
    exact le_iSup₂_of_le (δ*1) (tmem 1 ⟨zero_lt_one,le_rfl⟩) le_rfl
  · intro t ht
    refine le_trans ?_ (all.trans (le_of_lt hC))
    exact le_iSup₂_of_le (δ*t) (tmem t ht) le_rfl

#check terminal_jump
#print axioms terminal_jump

theorem terminal_restricted {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (S : Set Point) (R : Restricted a S P F)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Fin 2 → Paths.Field Ω) (η : Fin 2 → ℝ → Ω → ℝ → ℝ)
      (U : Fin 2 → Ω → Source)
      (hu : ∀ i, Paths.PredictableField F.predictable (u i)),
      (∀ i, Measurable[(F 0).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, (∀ᵐ w ∂P, g i w ∈ A)) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power (u i) (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (M : ℝ≥0 → Ω → Conv.Space),
          R.IsJump Conv.basis (Conv.integrand T γ (u i)) 0 T M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g i w) c (u i) w (M T w)))) →
      (∀ i, (∀ t > 0, Measurable (Function.uncurry (η i t)))) →
      (∀ i, (∀ t : ℝ, 0 < t → ∀ x, ∃ (L : ℝ≥0 → Ω → ℝ),
          R.IsJump b (pole t.toNNReal x γ (u i)) 0 t.toNNReal L ∧
          (fun w => η i t w x) =ᵐ[P] L t.toNNReal)) →
      (∀ i, Measurable (Function.uncurry (U i))) →
      (∀ i, (∀ᵐ ω ∂P,
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U i ω (t,x)) ∧
        Integrable (sink γ f (U i ω)) slab)) →
      (∀ i, (∀ t ∈ T, ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
        U i ω (t,x) = mild δ γ f (g i ω) (U i ω) (t,x) + η i (δ*t) ω x)) →
    ∀ i, (∀ᵐ ω ∂P, IntegrableOn (fun x => U i ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) P ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |U i ω (1,x) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂P) < ε := by
  have hg : γ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (one_div_pos.mpr (lt_trans zero_lt_one a.property.1)) hl,hg'⟩
  obtain ⟨d,e,s,sp,ρ,rp,H⟩ := Version.apply_corrected hg hf sf ha hc x₀ x₁ he
  obtain ⟨B,_,ht,hb⟩ := compact_restricted (I:=Icc x₀ x₁) isCompact_Icc M hl hg'
  obtain ⟨C,_,jt,jb⟩ := compact_restricted (I:=Icc d e) isCompact_Icc M hl hg'
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 s ∧ δ ∈ Ioc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sp),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with δ h h₁ h₂
    exact ⟨⟨h,le_of_lt h₁⟩,⟨h,le_of_lt h₂⟩⟩
  have pr := ENNReal.ofReal_pos.mpr rp
  filter_upwards [small,ht.eventually (gt_mem_nhds pr),jt.eventually (gt_mem_nhds pr)]
    with δ hd hB hC
  intro Ω m P _ F _ _ S R ι _ b g c u η U hu h0 ag cn hs me hv mu raw eqn i
  have hi := (ag i).mono fun w hw => ha (g i w) hw
  have first := hb P F S R b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have all := jb P F S R b (g i) c (u i) (η i) (hu i) (h0 i) hi cn (hs i) (me i) (hv i) δ hd.2
  have mg : Measurable (Function.uncurry (g i)) :=
    (h0 i).mono (MeasurableSpace.prod_mono (F.le 0) le_rfl) le_rfl
  let E : Ω → Source := fun ω p => η i (δ*p.1) ω p.2
  have tmem (t : ℝ) (ht : t ∈ T) : δ*t ∈ Ioc 0 δ :=
    ⟨mul_pos hd.1.1 ht.1,mul_le_of_le_one_right hd.1.1.le ht.2⟩
  refine H Ω P δ hd.1 (g i) (U i) E (ag i) mg (mu i) (raw i) (fun t ht => me i _ (tmem t ht).1) (eqn i) ?_ ?_
  · refine le_trans ?_ (first.trans (le_of_lt hB))
    exact le_iSup₂_of_le (δ*1) (tmem 1 ⟨zero_lt_one,le_rfl⟩) le_rfl
  · intro t ht
    refine le_trans ?_ (all.trans (le_of_lt hC))
    exact le_iSup₂_of_le (δ*t) (tmem t ht) le_rfl

#check terminal_restricted
#print axioms terminal_restricted

end SHEUnified.K3.Pair
