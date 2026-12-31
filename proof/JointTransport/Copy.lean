import JointTransport.Transfer
import Mathlib.Probability.Kernel.Disintegration.Unique

/- The extra coordinate is a path, never a second copy of the entire
original sample space. No regular conditional measure on that space is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.JointTransport
open Couple Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance cad_ne : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

universe u v
variable {Ω : Type u} {Δ : Type v} {E : Type*} [m : MeasurableSpace Ω]
    [d : MeasurableSpace Δ] [e : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Z : Ω → E} {X : Ω → Cad} {p : Δ → Ω} {y : Δ → Cad} {F : Filtration ℝ≥0 m}

structure Copy (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → E) (X : Ω → Cad)
    (Q : Measure Δ) (p : Δ → Ω) (y : Δ → Cad) : Prop where
  noise : Measurable Z
  path : Measurable X
  left : MeasurePreserving p Q P
  right : Measurable y
  rect : ∀ A B, MeasurableSet A → MeasurableSet B →
    Q.real (p ⁻¹' A ∩ y ⁻¹' B) = ∫ w in A, P[oneOn (X ⁻¹' B) | e.comap Z] w ∂P
  diagonal : X ∘ p =ᵐ[Q] y →
    ∀ᵐ w ∂P, condDistrib X Z P (Z w) = Measure.dirac (X w)

theorem copy_exists (P : Measure Ω) [IsProbabilityMeasure P] (hz : Measurable Z)
    (hx : Measurable X) :
    ∃ (T : Type u) (_ : MeasurableSpace T) (R : Measure T) (_ : IsProbabilityMeasure R)
      (_ : R.IsComplete) (p : T → Ω) (y : T → Cad), Copy P Z X R p y := by
  let K := (condDistrib X Z P).comap Z hz
  let L := P ⊗ₘ K
  let T := NullMeasurableSpace (Ω × Cad) L
  let R : Measure T := L.completion
  let l : T → Ω := fun z => z.1
  let r : T → Cad := fun z => z.2
  have hl : Measurable l := (measurable_fst.nullMeasurable (μ:=L)).measurable'
  have hr : Measurable r := (measurable_snd.nullMeasurable (μ:=L)).measurable'
  have hf : L.fst = P := Measure.fst_compProd P K
  have hp : MeasurePreserving l R P := by
    refine ⟨hl,?_⟩
    ext A hA
    rw [Measure.map_apply hl hA]
    exact (Measure.map_apply (μ:=L) measurable_fst hA).symm.trans
      (congrArg (fun M : Measure Ω => M A) hf)
  have hR : IsProbabilityMeasure R := ⟨measure_univ (μ:=L)⟩
  refine ⟨T,inferInstance,R,hR,inferInstance,l,r,hz,hx,hp,hr,?_,?_⟩
  · intro A B ha hb
    change L.real (A ×ˢ B) = ∫ w in A, P[(X ⁻¹' B).indicator (fun _ => (1:ℝ)) | e.comap Z] w ∂P
    have hc := condDistrib_ae_eq_condExp (μ:=P) hz hx hb
    rw [← integral_congr_ae (ae_restrict_of_ae hc)]
    simp only [measureReal_def,L]
    rw [Measure.compProd_apply_prod ha hb,integral_toReal
      (((measurable_condDistrib hb).mono hz.comap_le le_rfl).aemeasurable.restrict)
      (ae_of_all _ fun w => measure_lt_top (condDistrib X Z P (Z w)) _)]
    rfl
  · intro he
    have hK : P ⊗ₘ K = P ⊗ₘ Kernel.deterministic X hx := by
      rw [Measure.compProd_deterministic]
      change L = _
      conv_rhs => rw [← hf,Measure.fst,
        Measure.map_map (show Measurable (fun a => (a,X a)) from measurable_id.prodMk hx) measurable_fst]
      exact (Measure.map_congr (show (fun z : Ω × Cad => (z.1,X z.1)) =ᵐ[L] id from
        he.mono fun z h => Prod.ext rfl h) |>.trans Measure.map_id).symm
    have hc := (condKernel_compProd P K).symm
    have congrK : ∀ (M N : Measure (Ω × Cad)) [IsFiniteMeasure M] [IsFiniteMeasure N],
        M = N → M.condKernel = N.condKernel := by
      intro M N _ _ h
      subst N
      rfl
    rw [congrK _ _ hK] at hc
    filter_upwards [hc.trans (condKernel_compProd P (Kernel.deterministic X hx))] with w hw
    rw [Kernel.deterministic_apply] at hw
    exact hw

theorem Copy.project (j : Copy P Z X Q p y) {B : Set Cad} (hb : MeasurableSet B) :
    Q[oneOn (y ⁻¹' B) | m.comap p] =ᵐ[Q] P[oneOn (X ⁻¹' B) | e.comap Z] ∘ p := by
  have hm : Measurable (P[oneOn (X ⁻¹' B) | e.comap Z]) :=
    stronglyMeasurable_condExp.measurable.mono j.noise.comap_le le_rfl
  have xp : @Measurable Δ Ω (m.comap p) m p := measurable_iff_comap_le.mpr le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq j.left.measurable.comap_le
    (int_oneOn (j.right hb)) (fun _ _ _ =>
      ((j.left.integrable_comp hm.aestronglyMeasurable).mpr integrable_condExp).integrableOn)
    ?_ (hm.comp xp).aestronglyMeasurable).symm
  rintro _ ⟨A,ha,rfl⟩ _
  rw [set_oneOn (j.right hb),j.rect A B ha hb]
  exact (setIntegral_map (μ:=Q) (g:=p) ha hm.aestronglyMeasurable
    j.left.measurable.aemeasurable).symm.trans (by rw [j.left.map_eq])

theorem Copy.law (j : Copy P Z X Q p y) {B : Type*} [MeasurableSpace B]
    {S : Ω → B} (hs : Measurable S) (hz : Measurable[augment P (e.comap Z)] S) :
    P.map (fun w => (X w,S w)) = Q.map (fun z => (y z,S (p z))) := by
  have hm := j.path.prodMk hs
  have hn : Measurable (fun z => (y z,S (p z))) := j.right.prodMk (hs.comp j.left.measurable)
  haveI : IsProbabilityMeasure (P.map (fun w => (X w,S w))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure P))
  refine Measure.ext_prod ?_
  intro A T ha ht
  rw [Measure.map_apply hm (ha.prod ht),Measure.map_apply hn (ha.prod ht)]
  change P (X ⁻¹' A ∩ S ⁻¹' T) = Q (y ⁻¹' A ∩ p ⁻¹' (S ⁻¹' T))
  rw [inter_comm,inter_comm (y ⁻¹' A)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real _ = Q.real _
  obtain ⟨D,hD,he⟩ := hz ht
  rw [j.rect _ _ (hs ht) ha,← set_oneOn (j.path ha), setIntegral_congr_set he,
    setIntegral_congr_set (f:=P[oneOn (X ⁻¹' A) | e.comap Z]) he,
    setIntegral_condExp j.noise.comap_le (int_oneOn (j.path ha)) hD]

def Causal (P : Measure Ω) (F : Filtration ℝ≥0 m) (Z : Ω → E)
    (L : ℝ≥0 → MeasurableSpace Ω) : Prop :=
  ∀ t, L t ≤ F t ∧ ∀ f : Ω → ℝ, Integrable f P → Measurable[F t] f →
    P[f | e.comap Z] =ᵐ[P] P[f | L t]

variable {L : ℝ≥0 → MeasurableSpace Ω} {V : ℝ≥0 → MeasurableSpace Ω}

def seen (F : Filtration ℝ≥0 m) (X : Ω → Cad) (t : ℝ≥0) : MeasurableSpace Cad :=
  (inferInstance : MeasurableSpace Cad) ⊓ (F t).map X

theorem Copy.visible (j : Copy P Z X Q p y) (hc : Causal P F Z L)
    (t : ℝ≥0) (A : Set Δ) (ha : MeasurableSet[(F t).comap p ⊔ (seen F X t).comap y] A) :
    Visible Q p (F t) A := by
  refine visible_sup j.left.measurable
    ((MeasurableSpace.comap_mono (F.le t)).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono (show seen F X t ≤ _ from inf_le_left)).trans
      j.right.comap_le) ?_ A ha
  rintro _ _ ⟨U,hU,rfl⟩ ⟨T,hT,rfl⟩
  have hm : MeasurableSet T := hT.1
  have ht : MeasurableSet[F t] (X ⁻¹' T) := hT.2
  let g := P[oneOn (X ⁻¹' T) | L t]
  have hg : Measurable[F t] g :=
    stronglyMeasurable_condExp.measurable.mono (hc t).1 le_rfl
  have he := (hc t).2 (oneOn (X ⁻¹' T)) (int_oneOn (j.path hm))
    (measurable_const.indicator ht)
  have hx : MeasurableSet[m.comap p] (p ⁻¹' U) := ⟨U,F.le _ _ hU,rfl⟩
  have hd : oneOn (p ⁻¹' U ∩ y ⁻¹' T) = (p ⁻¹' U).indicator (oneOn (y ⁻¹' T)) := by
    ext z
    simp only [oneOn,indicator]
    split_ifs <;> grind
  refine ⟨U.indicator g,hg.indicator hU,?_⟩
  rw [hd]
  refine (condExp_indicator (int_oneOn (j.right hm)) hx).trans ?_
  filter_upwards [j.project hm,j.left.quasiMeasurePreserving.ae he] with z hz hw
  simp only [Function.comp_apply] at *
  by_cases hu : p z ∈ U
  · rw [indicator_of_mem (show z ∈ p ⁻¹' U from hu),indicator_of_mem hu,hz,hw]
  rw [indicator_of_notMem (show z ∉ p ⁻¹' U from hu),indicator_of_notMem hu]

variable [Q.IsComplete]

def Copy.raw (j : Copy P Z X Q p y) (F : Filtration ℝ≥0 m) : Filtration ℝ≥0 d where
  seq t := augment Q ((F t).comap p ⊔ (seen F X t).comap y)
  mono' := by
    rintro s t hst A ⟨B,hB,he⟩
    have h : seen F X s ≤ seen F X t :=
      inf_le_inf le_rfl (MeasurableSpace.map_mono (F.mono hst))
    exact ⟨B,(sup_le_sup (MeasurableSpace.comap_mono (F.mono hst))
      (MeasurableSpace.comap_mono h)) B hB,he⟩
  le' t := augment_le (sup_le
    ((MeasurableSpace.comap_mono (F.le t)).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono (show seen F X t ≤ _ from inf_le_left)).trans
      j.right.comap_le))

abbrev Copy.joint (j : Copy P Z X Q p y) (F : Filtration ℝ≥0 m) := (j.raw F).rightCont

instance Copy.complete (j : Copy P Z X Q p y) (F : Filtration ℝ≥0 m) :
    (j.joint F).IsComplete Q := by
  constructor
  intro A hA t
  apply (j.raw F).le_rightCont t
  refine ⟨∅,@MeasurableSet.empty _ ((F t).comap p ⊔ (seen F X t).comap y),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hA] with z hz
  exact iff_of_false hz (notMem_empty _)

theorem Copy.left_past (j : Copy P Z X Q p y) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    @Measurable Δ Ω (j.joint F t) (F t) p := by
  intro A hA
  apply (j.raw F).le_rightCont t
  exact ⟨_,(le_sup_left : (F t).comap p ≤ (F t).comap p ⊔ (seen F X t).comap y)
    _ ⟨A,hA,rfl⟩,.refl _ _⟩

theorem Copy.adapted (j : Copy P Z X Q p y) (ha : Adapted F (track X)) :
    Adapted (j.joint F) (track y) := by
  intro t A hA
  apply (j.raw F).le_rightCont t
  have hT : MeasurableSet[seen F X t] {x : Cad | x.val t ∈ A} :=
    ⟨((measurable_pi_apply t).comp measurable_subtypeVal) hA,ha t hA⟩
  exact ⟨_,(le_sup_right : (seen F X t).comap y ≤ (F t).comap p ⊔ (seen F X t).comap y)
    _ ⟨_,hT,rfl⟩,.refl _ _⟩

theorem Copy.indep [F.IsComplete P] [F.IsRightContinuous] (j : Copy P Z X Q p y)
    (hc : Causal P F Z L) (hv : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P)
    (t : ℝ≥0) : Indep (j.joint F t) ((V t).comap p) Q := by
  refine indep_of_visible j.left (J:=j.joint F) hv hi t ?_
  intro A hA
  refine visible_rightCont j.left (J:=j.raw F) ?_ hA
  rintro r S ⟨T,hT,he⟩
  exact ⟨T,j.visible hc r T hT,he⟩

end Unified.JointTransport

#check @Unified.JointTransport.copy_exists
#print axioms Unified.JointTransport.copy_exists
#check @Unified.JointTransport.Copy.project
#print axioms Unified.JointTransport.Copy.project
#check @Unified.JointTransport.Copy.law
#print axioms Unified.JointTransport.Copy.law
#check @Unified.JointTransport.Copy.visible
#print axioms Unified.JointTransport.Copy.visible
#check @Unified.JointTransport.Copy.complete
#print axioms Unified.JointTransport.Copy.complete
#check @Unified.JointTransport.Copy.left_past
#print axioms Unified.JointTransport.Copy.left_past
#check @Unified.JointTransport.Copy.adapted
#print axioms Unified.JointTransport.Copy.adapted
#check @Unified.JointTransport.Copy.indep
#print axioms Unified.JointTransport.Copy.indep
