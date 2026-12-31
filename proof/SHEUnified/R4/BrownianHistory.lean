import SHEUnified.R4.LatticeGaussianShift

noncomputable section
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped NNReal
namespace SHEUnified.R4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Finset ℤ} {W : S → ℝ≥0 → Ω → ℝ}

/-- Adjoining other independent paths does not destroy independence
between the observed past and the future increment of a single path. -/
theorem indep_history_join {A B C X : MeasurableSpace Ω}
    (hx : X ≤ m) (hb : B ≤ m) (ha : A ≤ X) (hc : C ≤ X)
    (hac : Indep A C P) (hxb : Indep X B P) : Indep (A ⊔ B) C P := by
  let G : Set (Set Ω) :=
    {u | ∃ a b, MeasurableSet[A] a ∧ MeasurableSet[B] b ∧ u = a ∩ b}
  have hA : A ≤ generateFrom G := fun a h =>
    measurableSet_generateFrom ⟨a,univ,h,@MeasurableSet.univ Ω B,(inter_univ a).symm⟩
  have hB : B ≤ generateFrom G := fun b h =>
    measurableSet_generateFrom ⟨univ,b,@MeasurableSet.univ Ω A,h,(univ_inter b).symm⟩
  have hG : generateFrom G ≤ m := by
    refine generateFrom_le ?_
    rintro _ ⟨a,b,hu,hv,rfl⟩
    exact (hx _ (ha _ hu)).inter (hb _ hv)
  have hπ : IsPiSystem G := by
    rintro _ ⟨a,b,hu,hv,rfl⟩ _ ⟨a',b',hu',hv',rfl⟩ _
    exact ⟨a ∩ a',b ∩ b',hu.inter hu',hv.inter hv',inter_inter_inter_comm ..⟩
  refine indep_of_indep_of_le_left ?_ (sup_le hA hB)
  refine IndepSets.indep hG (hc.trans hx) hπ (@isPiSystem_measurableSet Ω C)
    rfl (@generateFrom_measurableSet Ω C).symm ?_
  apply (IndepSets_iff _ _ _).mpr
  rintro _ c ⟨a,b,hu,hv,rfl⟩ (hw : MeasurableSet[C] c)
  have hab := (Indep_iff _ _ _).mp hxb
  rw [inter_right_comm,hab _ _ ((ha a hu).inter (hc c hw)) hv,
    (Indep_iff _ _ _).mp hac _ _ hu hw,hab _ _ (ha a hu) hv,mul_right_comm]

abbrev gridPast (W : S → ℝ≥0 → Ω → ℝ) (i : S) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : Iic s) => W i u ω) inferInstance

/-- Natural joint history, containing precisely the observed coordinates
of every driver at times up to the present time. -/
def gridHistory (W : S → ℝ≥0 → Ω → ℝ) (hm : ∀ i t, Measurable (W i t)) :
    Filtration ℝ≥0 m where
  seq s := ⨆ i, gridPast W i s
  mono' := by
    intro s t h
    refine iSup_mono fun i => ?_
    exact comap_le_comap_of_eq_comp
      (fun x : Iic t → ℝ => fun r : Iic s => x ⟨r.val,r.property.trans h⟩)
      (Measurable.of_eval fun _ => measurable_pi_apply _) rfl
  le' s := iSup_le fun i =>
    (Measurable.of_eval (f := fun ω (u : Iic s) => W i u ω) fun u => hm i u).comap_le

theorem gridHistory_adapted (hm : ∀ i t, Measurable (W i t)) (i : S) :
    Adapted (gridHistory W hm) (W i) := by
  intro s
  refine Measurable.of_comap_le (le_iSup_of_le i ?_ : _ ≤ ⨆ j, gridPast W j s)
  exact comap_le_comap_of_eq_comp (fun x : Iic s → ℝ => x ⟨s,mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (X := fun _ : Iic s => ℝ) ⟨s,mem_Iic.mpr le_rfl⟩) rfl

/-- In the joint natural filtration the fresh-increment condition follows
from the independent Brownian laws, including independence from all other cells. -/
theorem gridHistory_brownian (hm : ∀ i t, Measurable (W i t))
    (hw : ∀ i, IsBrownianReal (W i) P)
    (hi : iIndepFun (fun i ω t => W i t ω) P) (i : S) :
    CellBrownian P (gridHistory W hm) (W i) := by
  refine ⟨hw i,gridHistory_adapted hm i,?_⟩
  intro s t hst
  let X (j : S) := MeasurableSpace.comap (fun ω u => W j u ω) inferInstance
  let B := ⨆ j ∈ ({i}ᶜ : Set S), X j
  let C := MeasurableSpace.comap (W i t - W i s) inferInstance
  letI : MeasurableSpace Ω := m
  have hx (j : S) : X j ≤ m := (Measurable.of_eval (f := fun ω u => W j u ω) (hm j)).comap_le
  have hb : B ≤ m := iSup₂_le fun j _ => hx j
  have ha (j : S) : gridPast W j s ≤ X j :=
    comap_le_comap_of_eq_comp (fun x : ℝ≥0 → ℝ => fun r : Iic s => x r)
      (Measurable.of_eval fun _ => measurable_pi_apply _) rfl
  have hc : C ≤ X i := comap_le_comap_of_eq_comp
    (fun x : ℝ≥0 → ℝ => x t - x s) ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).sub
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) s)) rfl
  have hac : Indep (gridPast W i s) C P := by
    have v := ((hw i).toIsPreBrownianReal.indepFun_shift s).symm.comp
      measurable_id (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (t-s))
    rw [IndepFun_iff_Indep] at v
    simpa only [gridPast,C,Pi.sub_def,Function.comp_def,id_eq,add_tsub_cancel_of_le hst] using v
  have hxb : Indep (X i) B P := by
    have hdis : Disjoint ({i} : Set S) {i}ᶜ := disjoint_compl_right
    exact indep_of_indep_of_le_left (indep_iSup_of_disjoint hx hi.iIndep hdis)
      (le_iSup₂ (f := fun j (_ : j ∈ ({i} : Set S)) => X j) i (mem_singleton i))
  refine indep_of_indep_of_le_left
    (indep_history_join (hx i) hb (ha i) hc hac hxb) ?_
  change (⨆ j, gridPast W j s) ≤ gridPast W i s ⊔ B
  refine iSup_le fun j => ?_
  by_cases h : j = i
  · subst j
    exact le_sup_left
  · exact le_trans (le_iSup₂_of_le (f := fun j (_ : j ∈ ({i}ᶜ : Set S)) => X j)
      j (show j ∈ ({i}ᶜ : Set S) from h) (ha j) :
      gridPast W j s ≤ B) le_sup_right

/-- For solutions adapted to the natural filtration, the independent
standard Brownian laws suffice; no separate increment hypothesis is needed. -/
theorem lattice_gaussian_shift_order_natural
    (hm : ∀ i t, Measurable (W i t)) (hw : ∀ i, IsBrownianReal (W i) P)
    (hi : iIndepFun (fun i ω t => W i t ω) P)
    {l : ℝ} {e : S → ℝ} {b : ℝ → ℝ} {h : S → ℝ≥0 → ℝ} {L : ℝ≥0}
    {U V : ℝ≥0 → Ω → S → ℝ}
    (hl : 0 < l) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hb : ∀ x, 0 ≤ b x) (hL : LipschitzWith L b)
    (hh : ∀ i t, 0 ≤ h i t) (hms : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : GaussianGridSolution P (gridHistory W hm) W l e b 0 U)
    (hv : GaussianGridSolution P (gridHistory W hm) W l e b h V)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t i, U t ω i ≤ V t ω i := by
  exact lattice_gaussian_shift_order hw (gridHistory_adapted hm)
    (fun i => (gridHistory_brownian hm hw hi i).fresh) hi hl he hb hL hh hms hd hu hv hz

end SHEUnified.R4
