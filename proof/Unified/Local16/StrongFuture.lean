import Unified.Local16.StrongKernel
import Unified.DotTakeover.StableFullArray
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Independence.Basic

/- A deterministic shift is fixed for all realizations. Conditioning the
shifted pair yields the right initial state and the original future law.
The remaining conditional weak-equation step is kept separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance future_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
variable {Ω Δ Γ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] [MeasurableSpace Γ]
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    {p : Γ → Ω} {q : Γ → Δ} {A B : Ω → E} {C D : Δ → E} {g : E → E}

/-- A shift read on one reference noise also works on any other realization
when the arrays at both times agree on a coupling. -/
theorem future_descend [MeasurableEq E] (hp : MeasurePreserving p R P)
    (hq : MeasurePreserving q R Q) (ha : Measurable A) (hb : Measurable B)
    (hg : Measurable g) (he : D =ᵐ[Q] g ∘ C)
    (h0 : A ∘ p =ᵐ[R] C ∘ q) (hr : B ∘ p =ᵐ[R] D ∘ q) :
    B =ᵐ[P] g ∘ A := by
  rw [← hp.map_eq]
  refine (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun hb (hg.comp ha))).mpr ?_
  filter_upwards [h0,hr,hq.quasiMeasurePreserving.ae he] with w h k h'
  exact k.trans (h'.trans (congrArg g h.symm))

variable [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E] {X : Ω → Cad}

def cutLaw (P : Measure Ω) (X : Ω → Cad) (B : Ω → E) (r : ℝ≥0) :
    Measure (State × E × Cad) :=
  P.map fun w => ((X w).val r,B w,tail r (X w))

omit [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E] in
theorem cut_meas (hx : Measurable X) (hb : Measurable B) (r : ℝ≥0) :
    Measurable (fun w => ((X w).val r,B w,tail r (X w))) :=
  ((measurable_pi_apply r).comp (measurable_subtypeVal.comp hx)).prodMk
    (hb.prodMk ((meas_tail r).comp hx))

instance cut_finite (X : Ω → Cad) (B : Ω → E) (r : ℝ≥0) : IsFiniteMeasure (cutLaw P X B r) := by
  unfold cutLaw
  infer_instance

theorem cut_start (hx : Measurable X) (hb : Measurable B) (r : ℝ≥0) :
    ∀ᵐ ν ∂(cutLaw P X B r).fst,
      ∀ᵐ z ∂(cutLaw P X B r).condKernel ν, z.2.val 0 = ν := by
  apply Measure.ae_ae_of_ae_compProd (p:=fun z : State × E × Cad => z.2.2.val 0 = z.1)
  rw [Measure.disintegrate]
  have hm : Measurable (fun z : State × E × Cad => z.2.2.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
  refine (ae_map_iff (cut_meas hx hb r).aemeasurable
    (measurableSet_eq_fun hm measurable_fst)).mpr ?_
  filter_upwards with w
  change (X w).val (r+0) = (X w).val r
  rw [add_zero]

theorem cut_noise (hx : Measurable X) (hb : Measurable B) (r : ℝ≥0)
    (hi : IndepFun (fun w => (X w).val r) B P) :
    ∀ᵐ ν ∂(cutLaw P X B r).fst, ((cutLaw P X B r).condKernel ν).fst = P.map B := by
  let J := cutLaw P X B r
  have ht : Measurable (fun w => (X w).val r) :=
    (measurable_pi_apply r).comp (measurable_subtypeVal.comp hx)
  have hm := cut_meas hx hb r
  have h1 : J.fst = P.map (fun w => (X w).val r) := by
    rw [Measure.fst,show J = P.map (fun w => ((X w).val r,B w,tail r (X w))) from rfl,
      Measure.map_map measurable_fst hm]
    rfl
  have h : J.fst ⊗ₘ J.condKernel.map Prod.fst = J.fst ⊗ₘ Kernel.const State (P.map B) := by
    rw [Measure.compProd_map measurable_fst,Measure.disintegrate,Measure.compProd_const,h1]
    change (P.map (fun w => ((X w).val r,B w,tail r (X w)))).map _ = _
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) hm]
    exact hi.map_prod_eq_prod_map_map ht.aemeasurable hb.aemeasurable
  letI : IsMarkovKernel (J.condKernel.map Prod.fst) :=
    Kernel.IsMarkovKernel.map J.condKernel measurable_fst
  have hL := condKernel_compProd J.fst (J.condKernel.map Prod.fst)
  have hR := condKernel_compProd J.fst (Kernel.const State (P.map B))
  have transport {L R : Measure (State × E)} [IsFiniteMeasure L] [IsFiniteMeasure R]
      (e : L = R) : L.condKernel = R.condKernel := by
    subst R
    rfl
  rw [transport h] at hL
  filter_upwards [hL.symm.trans hR] with ν hν
  rw [Kernel.map_apply _ measurable_fst,Kernel.const_apply] at hν
  exact hν

omit [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E] in
/-- The shifted joint law can be checked on the canonical input. -/
theorem cut_same {ρ : Measure E} {μ : State} {f : Reader E}
    (hp : MeasurePreserving A P ρ) (hf : Measurable f) (hg : Measurable g)
    (he : B =ᵐ[P] g ∘ A) (hr : ∀ᵐ w ∂P, f (μ,A w) = X w) (r : ℝ≥0) :
    cutLaw P X B r = cutLaw ρ (fun a => f (μ,a)) g r := by
  unfold cutLaw
  have hm : Measurable (fun a => f (μ,a)) := hf.comp measurable_prodMk_left
  rw [← hp.map_eq,Measure.map_map (cut_meas hm hg r) hp.measurable]
  apply Measure.map_congr
  filter_upwards [he,hr] with w hw h
  change ((X w).val r,B w,tail r (X w)) = ((f (μ,A w)).val r,g (A w),tail r (f (μ,A w)))
  rw [h]
  exact Prod.ext rfl (Prod.ext hw rfl)

theorem weak_after_canonical {ρ : Measure E} [IsProbabilityMeasure ρ] {μ : State}
    {f : Reader E} (hp : MeasurePreserving A P ρ)
    (hf : Measurable f) (hg : Measurable g)
    (he : B =ᵐ[P] g ∘ A) (hr : ∀ᵐ w ∂P, f (μ,A w) = X w)
    (r : ℝ≥0) (Weak : State → Measure (E × Cad) → Prop) :
    WeakAfter P X B r Weak ↔ WeakAfter ρ (fun a => f (μ,a)) g r Weak := by
  have aux {J L : Measure (State × E × Cad)} [IsFiniteMeasure J] [IsFiniteMeasure L]
      (he : J = L) :
      (∀ᵐ ν ∂J.fst, Weak ν (J.condKernel ν)) ↔ (∀ᵐ ν ∂L.fst, Weak ν (L.condKernel ν)) := by
    subst L
    rfl
  exact aux (cut_same hp hf hg he hr r)

theorem restart_canonical {ρ : Measure E} [IsProbabilityMeasure ρ] {μ : State}
    {K : Laws E} [IsMarkovKernel K] {f : Reader E} (hf : Measurable f)
    (hs : Carries K f) (r : ℝ≥0) (hg : Measurable g)
    {Weak : State → Measure (E × Cad) → Prop}
    (hu : ∀ ν L, Weak ν L → L = K ν)
    (h : WeakAfter ρ (fun a => f (μ,a)) g r Weak) :
    ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a) := by
  filter_upwards [restart_of_weak hf hs r (hf.comp measurable_prodMk_left)
    hg.aemeasurable hu h] with a ha using Subtype.ext (funext ha)

section IrregularCut
open Stable Group17.StableArray SheTheorem
variable {Ω₁ : Type*} [m : MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
  {F : Filtration ℝ≥0 m} [F.IsComplete P₁] {δ : Index}

omit [F.IsComplete P₁] in
theorem white_future_indep {ι : Type*} (W : WhiteNoise P₁ F) (r : ℝ≥0)
    (A : ι → NoiseSet) (ha : ∀ i p, p ∈ (A i).carrier → (r:ℝ) < p.1)
    {V : Ω₁ → State} (hv : Measurable[F r] V) :
    IndepFun V (fun w i => Gaussian.driver W (A i) w) P₁ := by
  have hi (i) : Measurable[futureNoise W.value r] (W.value (A i)) :=
    Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (r:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,ha i⟩)
  have hm : Measurable[futureNoise W.value r] (fun w i => Gaussian.driver W (A i) w) := by
    let := futureNoise W.value r
    exact measurable_pi_iff.mpr fun i => (hi i).const_mul (Real.sqrt 2)
  exact indep_of_indep_of_le (W.future r) hv.comap_le hm.comap_le

/-- No atom at a fixed time. Counts through r are read from rational cuts
strictly below r, including when the original filtration jumps at r. -/
theorem marked_count_left (D : MarkedPRM δ P₁ F) (r : ℝ≥0) (hr : 0 < r)
    (A : Window δ) (ha : ∀ p ∈ A.carrier, p.1 ≤ r) :
    Measurable[⨆ i : {q : ℚ // 0 ≤ q ∧ (q:ℝ) < (r:ℝ)}, F (i.val:ℝ).toNNReal] (D.count A) := by
  let I := {q : ℚ // 0 ≤ q ∧ (q:ℝ) < (r:ℝ)}
  let t (i : I) := (i.val:ℝ).toNNReal
  have h0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  let o : I := ⟨0,le_rfl,by simpa using h0⟩
  have hn : @nulls Ω₁ m P₁ ≤ (⨆ i : I, F (t i)) := by
    apply le_trans _ (le_iSup (fun i => F (t i)) o)
    exact MeasurableSpace.generateFrom_le fun _ h =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P₁) h (t o)
  let T := fun i : I => A.carrier ∩ {p : Point | (p.1:ℝ) ≤ (i.val:ℝ)}
  have hm : Monotone T := by
    intro i j h p hp
    have hp' : (p.1:ℝ) ≤ (i.val:ℝ) := hp.2
    have hij : (i.val:ℝ) ≤ (j.val:ℝ) := Rat.cast_le.mpr (show i.val ≤ j.val from h)
    exact ⟨hp.1,hp'.trans hij⟩
  have hi (i : I) : Measurable[(⨆ i : I, F (t i))] (fun w => D.N w (T i)) := by
    let W : Window δ := ⟨T i,A.measurable.inter
        (measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_fst) measurable_const),
      ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩
    have hw : Measurable[(⨆ i : I, F (t i))] (D.count W) :=
      (D.past (t i) W (fun p hp => NNReal.coe_le_coe.mp
        (le_trans (show (p.1:ℝ) ≤ (i.val:ℝ) from hp.2) (Real.le_coe_toNNReal _)))).mono
          (le_iSup (fun j => F (t j)) i) le_rfl
    exact meas_congr (m:=m) (P:=P₁) hn
      ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hw)
        ((D.version W).mono fun _ h => h.symm)
  have hall : Measurable[(⨆ i : I, F (t i))] (fun w => ⨆ i, D.N w (T i)) := by
    let := (⨆ i : I, F (t i))
    exact Measurable.iSup hi
  have he : (fun w => ⨆ i, D.N w (T i)) =ᵐ[P₁] (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A := by
    have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
      (time_fibre_null δ r)
    filter_upwards [hz,D.version A] with w h hA
    rw [← hm.measure_iUnion]
    refine (measure_congr ?_).trans hA
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with p hp
    refine ⟨fun h => (mem_iUnion.mp h).choose_spec.1,fun h => ?_⟩
    have hl : (p.1:ℝ) < (r:ℝ) := NNReal.coe_lt_coe.mpr ((ha p h).lt_of_ne hp)
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hl
    have hq0 : 0 ≤ q := by exact_mod_cast p.1.coe_nonneg.trans hq.le
    exact mem_iUnion.mpr ⟨⟨q,hq0,hqr⟩,h,hq.le⟩
  have hm' := meas_congr (m:=m) (P:=P₁) hn hall he
  let := (⨆ i : I, F (t i))
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
    Nat.cast_injective).measurable_comp_iff.mp hm'

/-- The hypothesis on V is precisely measurability for Couple.jumpPast.
For r = 0 the future factorization uses the zero rational cut directly. -/
theorem marked_future_indep (D : MarkedPRM δ P₁ F) (r : ℝ≥0) {V : Ω₁ → State}
    (hv : Measurable[(⨆ A : {A : Window δ // ∀ p ∈ A.carrier, p.1 ≤ r},
      MeasurableSpace.comap (D.count A.val) inferInstance) ⊔ nulls P₁] V) :
    IndepFun V (futureArray D r) P₁ := by
  rcases eq_or_lt_of_le (show 0 ≤ r from zero_le) with h|hr
  · subst r
    have hx : Measurable[F 0] V := hv.mono (sup_le
      (iSup_le fun A => (D.past _ A.val A.property).comap_le)
      (MeasurableSpace.generateFrom_le fun _ hs =>
        Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P₁) hs 0)) le_rfl
    have hi := future_indep D 0 le_rfl
    simp only [Rat.cast_zero,Real.toNNReal_zero] at hi
    apply indep_of_indep_of_le hi hx.comap_le
    exact (futureArray_meas_eval D 0 (c:=.future 0)
      (fun t ht => by change (↑(0:ℚ):ℝ) < (t:ℝ); simpa using NNReal.coe_lt_coe.mpr ht)).comap_le
  let I := {q : ℚ // 0 ≤ q ∧ (q:ℝ) < (r:ℝ)}
  let H (i : I) := F (i.val:ℝ).toNNReal
  have hi (i : I) : Indep (H i) (MeasurableSpace.comap (futureArray D r) inferInstance) P₁ := by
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
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P₁) h _
end IrregularCut

end Unified.Local16.Strong

#check @Unified.Local16.Strong.future_descend
#print axioms Unified.Local16.Strong.future_descend
#check @Unified.Local16.Strong.cut_meas
#print axioms Unified.Local16.Strong.cut_meas
#check @Unified.Local16.Strong.cut_start
#print axioms Unified.Local16.Strong.cut_start
#check @Unified.Local16.Strong.cut_noise
#print axioms Unified.Local16.Strong.cut_noise
#check @Unified.Local16.Strong.cut_same
#print axioms Unified.Local16.Strong.cut_same
#check @Unified.Local16.Strong.weak_after_canonical
#print axioms Unified.Local16.Strong.weak_after_canonical
#check @Unified.Local16.Strong.restart_canonical
#print axioms Unified.Local16.Strong.restart_canonical
#check @Unified.Local16.Strong.white_future_indep
#print axioms Unified.Local16.Strong.white_future_indep
#check @Unified.Local16.Strong.marked_count_left
#print axioms Unified.Local16.Strong.marked_count_left
#check @Unified.Local16.Strong.marked_future_indep
#print axioms Unified.Local16.Strong.marked_future_indep
