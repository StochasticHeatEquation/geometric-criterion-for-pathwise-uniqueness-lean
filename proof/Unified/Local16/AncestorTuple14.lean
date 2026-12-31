import Unified.Local16.AncestorHistory14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open Stable Couple
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

section Physical
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P]
  {S : Type*} [MeasurableSpace S] {δ : Stable.Index}

/-- Generalization of the verified StrongFuture order-one independence,
changing only its codomain to an arbitrary history vector. -/
theorem white_vector_future (W : WhiteNoise P F) (r : ℝ≥0) {V : Ω → S}
    (hv : Measurable[F r] V) : IndepFun V (futureWhite W r) P := by
  let A (i : Sheet .all) := (G23.JointLaw.cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
  have ha (i) (p) (hp : p ∈ (A i).carrier) : (r:ℝ) < p.1 :=
    lt_of_le_of_lt (NNReal.coe_le_coe.mpr (show r ≤ r + startQ i.val from le_self_add)) hp.1.1
  have hi (i) : Measurable[futureNoise W.value r] (W.value (A i)) :=
    Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (r:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,ha i⟩)
  have hm : Measurable[futureNoise W.value r] (futureWhite W r) := by
    let := futureNoise W.value r
    exact measurable_pi_iff.mpr fun i => (hi i).const_mul (Real.sqrt 2)
  exact indep_of_indep_of_le (W.future r) hv.comap_le hm.comap_le

/-- Same proof as the accepted real marked cut, with a vector of states.
Rational cuts are approached strictly below r, and the actual PRM has
no deterministic-time atom. -/
theorem marked_vector_future (D : MarkedPRM δ P F) (r : ℝ≥0) {V : Ω → S}
    (hv : Measurable[jumpPast D r] V) : IndepFun V (futureArray D r) P := by
  rcases eq_or_lt_of_le (show 0 ≤ r from zero_le) with h|hr
  · subst r
    have hx : Measurable[F 0] V := hv.mono (sup_le
      (iSup_le fun A => (D.past _ A.val A.property).comap_le)
      (MeasurableSpace.generateFrom_le fun _ hs =>
        Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) hs 0)) le_rfl
    have hi := future_indep D 0 le_rfl
    simp only [Rat.cast_zero,Real.toNNReal_zero] at hi
    apply indep_of_indep_of_le hi hx.comap_le
    exact (futureArray_meas_eval D 0 (c:=.future 0)
      (fun t ht => by change (↑(0:ℚ):ℝ) < (t:ℝ); simpa using NNReal.coe_lt_coe.mpr ht)).comap_le
  let I := {q : ℚ // 0 ≤ q ∧ (q:ℝ) < (r:ℝ)}
  let H (i : I) := F (i.val:ℝ).toNNReal
  have hi (i : I) : Indep (H i) (MeasurableSpace.comap (futureArray D r) inferInstance) P := by
    apply indep_of_indep_of_le_right (future_indep D i.val i.property.1)
    exact (futureArray_meas_eval D r (c:=.future i.val)
      (fun t ht => i.property.2.trans (NNReal.coe_lt_coe.mpr ht))).comap_le
  have hmono : Monotone H := fun _ _ h => F.mono (Real.toNNReal_mono (Rat.cast_le.mpr h))
  have hi' := indep_iSup_of_monotone hi (fun _ => F.le _)
    (futureArray_meas_filtered D r).comap_le hmono
  refine indep_of_indep_of_le_left hi' (hv.comap_le.trans (sup_le (iSup_le ?_) ?_))
  · exact fun A => (marked_count_left D r hr A.val A.property).comap_le
  · let o : I := ⟨0,le_rfl,by simpa using NNReal.coe_lt_coe.mpr hr⟩
    apply le_trans _ (le_iSup H o)
    exact MeasurableSpace.generateFrom_le fun _ h =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) h _
end Physical

theorem indep_descend_map {Ω E S T : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {N : Ω → E}
    (hN : MeasurePreserving N P ρ) {V : E → S} {g : E → T}
    (hV : Measurable V) (hg : Measurable g)
    (hi : IndepFun (V ∘ N) (g ∘ N) P) : IndepFun V g ρ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hg.aemeasurable).mpr
  rw [← hN.map_eq,Measure.map_map (hV.prodMk hg) hN.measurable,
    Measure.map_map hV hN.measurable,Measure.map_map hg hN.measurable]
  exact hi.map_prod_eq_prod_map_map (hV.comp hN.measurable).aemeasurable
    (hg.comp hN.measurable).aemeasurable

/-- A countable collection of actual states from a single Gaussian
realization, not independent copies of one-point solutions. -/
theorem white_tuple_future {γ : ℝ} {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (hr : WhiteRestart.{0} ρ f) (r : ℝ≥0) :
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      (∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        futureWhite W r =ᵐ[P] g ∘ whiteRecord W) ∧
      (∀ μ : FM, ∀ᵐ z ∂ρ, tail r (f (μ,z)) = f ((f (μ,z)).val r,g z)) ∧
      ∀ {I : Type} [Countable I] [Nonempty I] (M : I → FM),
        IndepFun (fun z i => readState f (M i) r z) g ρ := by
  obtain ⟨g,hg,he,hrestart⟩ := hr r
  refine ⟨g,hg,he,hrestart,?_⟩
  intro I _ hI M
  obtain ⟨S,hc,W,X,u,hx,_⟩ := white_common M b h
  let i₀ : I := Classical.choice hI
  have hp := (white_original (b:=b) (hx i₀) hf).1
  have hm : Measurable (fun z i => readState f (M i) r z) :=
    measurable_pi_iff.mpr fun i => readState_meas hf.measurable (M i) r
  have hev : (fun w i => readState f (M i) r (whiteRecord W w)) =ᵐ[S.P]
      (fun w i => X i r w) := by
    filter_upwards [ae_all_iff.mpr fun i => (white_original (b:=b) (hx i) hf).2]
      with w hw
    exact funext fun i => hw i r
  have had0 (i : I) : Measurable[S.ℱ r] (X i r) := (hx i).data.adapted r
  have had : Measurable[S.ℱ r] (fun w i => X i r w) := by
    letI : MeasurableSpace S.Ω := S.ℱ r
    exact measurable_pi_iff.mpr had0
  have hi := white_vector_future W r had
  exact indep_descend_map hp hm hg (hi.congr hev.symm (he W))

/-- Same tuple result on one actual marked PRM and compensated array,
for the full original stable parameter range. -/
theorem marked_tuple_future {γ : ℝ} (δ : Stable.Index) {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ) {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (hr : MarkedRestart.{0} δ ρ f) (r : ℝ≥0) :
    ∃ g : MarkedData → MarkedData, Measurable g ∧
      (∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F),
        futureArray D r =ᵐ[P] g ∘ fullArray D .all) ∧
      (∀ μ : FM, ∀ᵐ z ∂ρ, tail r (f (μ,z)) = f ((f (μ,z)).val r,g z)) ∧
      ∀ {I : Type} [Countable I] [Nonempty I] (M : I → FM),
        IndepFun (fun z i => readState f (M i) r z) g ρ := by
  obtain ⟨g,hg,he,hrestart⟩ := hr r
  refine ⟨g,hg,he,hrestart,?_⟩
  intro I _ hI M
  obtain ⟨S,hc,D,X,u,hx,_⟩ := marked_common M δ b h
  let i₀ : I := Classical.choice hI
  have hp := (marked_original_map (b:=b) (hx i₀) hf).1
  have hm : Measurable (fun z i => readState f (M i) r z) :=
    measurable_pi_iff.mpr fun i => readState_meas hf.measurable (M i) r
  have hev : (fun w i => readState f (M i) r (fullArray D .all w)) =ᵐ[S.P]
      (fun w i => X i r w) := by
    filter_upwards [ae_all_iff.mpr fun i => (marked_original_map (b:=b) (hx i) hf).2]
      with w hw
    exact funext fun i => hw i r
  have had0 (i : I) : Measurable[jumpPast D r] (X i r) := marked_adapted (b:=b) (hx i) r
  have had : Measurable[jumpPast D r] (fun w i => X i r w) := by
    letI : MeasurableSpace S.Ω := jumpPast D r
    exact measurable_pi_iff.mpr had0
  have hi := marked_vector_future D r had
  exact indep_descend_map hp hm hg (hi.congr hev.symm (he D))

#print axioms white_vector_future
#print axioms marked_vector_future
#print axioms indep_descend_map
#print axioms white_tuple_future
#print axioms marked_tuple_future
end Unified.Local16.Ancestor14
