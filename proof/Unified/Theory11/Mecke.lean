import Unified.RenewMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Finite-window insertion for the complete, possibly infinite, PRM record. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Theory11
namespace Insertion

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

open Classical

theorem poisson_step (r : ℝ≥0) (n : ℕ) :
    ((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n+1} =
      (r : ℝ≥0∞) * poissonMeasure r {n} := by
  rw [poissonMeasure_singleton,poissonMeasure_singleton,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (n+1)),← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (r : ℝ) from r.val_nonneg)]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

section Cells
variable {ι : Type} [Fintype ι]

def raiseCount (j : ι) (v : ι → ℕ) : ι → ℕ :=
  fun i => v i + if i = j then 1 else 0

omit [Fintype ι] in
theorem raise_inj (j : ι) : Function.Injective (raiseCount j) := by
  intro v w h
  funext i
  exact Nat.add_right_cancel (congrFun h i)

theorem pi_step (r : ι → ℝ≥0) (j : ι) (v : ι → ℕ) :
    (raiseCount j v j : ℝ≥0∞) * Measure.pi (fun i => poissonMeasure (r i)) {raiseCount j v} =
      (r j : ℝ≥0∞) * Measure.pi (fun i => poissonMeasure (r i)) {v} := by
  rw [Measure.pi_singleton,Measure.pi_singleton,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => poissonMeasure (r i) {v i}) (Finset.mem_univ j),
    ← mul_assoc,← mul_assoc]
  have e : raiseCount j v j = v j + 1 := by simp [raiseCount]
  rw [e,poisson_step]
  apply congrArg (fun x => (r j : ℝ≥0∞) * poissonMeasure (r j) {v j} * x)
  apply Finset.prod_congr rfl
  intro i hi
  simp [raiseCount,(Finset.mem_erase.mp hi).1]

theorem pi_size_bias (r : ι → ℝ≥0) (j : ι) (f : (ι → ℕ) → ℝ≥0∞) :
    (∫⁻ v, (v j : ℝ≥0∞) * f v ∂Measure.pi (fun i => poissonMeasure (r i))) =
      (r j : ℝ≥0∞) * ∫⁻ v, f (raiseCount j v) ∂Measure.pi (fun i => poissonMeasure (r i)) := by
  let Q := Measure.pi (fun i => poissonMeasure (r i))
  let g := fun v : ι → ℕ => (v j : ℝ≥0∞) * f v * Q {v}
  have hs : Function.support g ⊆ range (raiseCount j) := by
    intro v hv
    have h : v j ≠ 0 := by
      intro he
      exact hv (by simp [g,he])
    refine ⟨fun i => if i = j then v i - 1 else v i,?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      simpa [raiseCount] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
    · simp [raiseCount,hi]
  rw [lintegral_countable',lintegral_countable',← ENNReal.tsum_mul_left]
  change (∑' v, g v) = _
  rw [← (raise_inj j).tsum_eq hs]
  refine tsum_congr fun v => ?_
  unfold g Q
  rw [mul_comm _ (f _),mul_assoc,pi_step]
  ac_rfl

theorem count_bias (A : ι → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier))
    (j : ι) (f : (ι → ℕ) → ℝ≥0∞) :
    (∫⁻ ω, (D.count (A j) ω : ℝ≥0∞) * f (fun i => D.count (A i) ω) ∂P) =
      intensity a (A j).carrier * ∫⁻ ω, f (raiseCount j (fun i => D.count (A i) ω)) ∂P := by
  let V := fun ω i => D.count (A i) ω
  have hm : Measurable V := measurable_pi_iff.mpr fun i => D.measurable _
  have hl : P.map V = Measure.pi (fun i => poissonMeasure (intensity a (A i).carrier).toNNReal) := by
    unfold V
    rw [(disjointCounts D A hd).map_fun_eq_pi_map
      (fun i => (D.measurable _).aemeasurable)]
    simp only [D.law]
  have h := pi_size_bias (fun i => (intensity a (A i).carrier).toNNReal) j f
  rw [← hl,lintegral_map (measurable_of_countable (fun v => (v j : ℝ≥0∞) * f v)) hm,
    lintegral_map (measurable_of_countable (fun v => f (raiseCount j v))) hm,
    ENNReal.coe_toNNReal (A j).finite] at h
  exact h

variable (A : ι → Window a)

def readings (A : ι → Window a) (ν : Measure Point) (i : ι) := ν (A i).carrier

omit [Fintype ι] in
theorem readings_meas : Measurable (readings A) :=
  measurable_pi_iff.mpr fun i => Measure.measurable_coe (A i).measurable

/-- The cells are precisely the membership patterns of MildShiftPRMJoint. -/
theorem split_window (i : ι) :
    (A i).carrier = ⋃ b : {b : ι → Prop // b i}, (atom A b.val).carrier := by
  ext p
  constructor
  · intro hp
    exact mem_iUnion.mpr ⟨⟨(fun j => p ∈ (A j).carrier),hp⟩,
      mem_iUnion.mpr ⟨i,hp⟩,mem_iInter.mpr fun _ => Iff.rfl⟩
  · intro hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact (show p ∈ (A i).carrier ↔ b.val i from mem_iInter.mp hb.2 i).mpr b.property

def rebuild (v : (ι → Prop) → ℕ) (i : ι) :=
  ∑' b : {b : ι → Prop // b i}, (v b.val : ℝ≥0∞)

theorem rebuild_eq (ν : Measure Point) (v : (ι → Prop) → ℕ)
    (hv : ∀ b, ν (atom A b).carrier = v b) : readings A ν = rebuild v := by
  funext i
  unfold readings rebuild
  rw [split_window A i,measure_iUnion (fun _ _ h => atom_disjoint A (Subtype.val_injective.ne h))
    (fun b => (atom A b.val).measurable)]
  exact tsum_congr fun b => hv b.val

theorem rebuild_add (ν : Measure Point) (v : (ι → Prop) → ℕ)
    (hv : ∀ b, ν (atom A b).carrier = v b) (j : ι → Prop) {p : Point}
    (hp : p ∈ (atom A j).carrier) :
    readings A (ν + Measure.dirac p) = rebuild (raiseCount j v) := by
  apply rebuild_eq
  intro b
  rw [FunLike.coe_add, Pi.add_apply,hv,Measure.dirac_apply' _ (atom A b).measurable]
  by_cases he : b = j
  · subst b
    simp [raiseCount,hp]
  · have hn : p ∉ (atom A b).carrier := fun h => disjoint_left.mp (atom_disjoint A he) h hp
    simp [raiseCount,he,hn]

theorem cell_integral (j : ι → Prop) (g : (ι → ℝ≥0∞) → ℝ≥0∞) :
    (∫⁻ ω, D.N ω (atom A j).carrier * g (readings A (D.N ω)) ∂P) =
      ∫⁻ p in (atom A j).carrier, ∫⁻ ω, g (readings A (D.N ω + Measure.dirac p)) ∂P
        ∂intensity a := by
  have hv := ae_all_iff.mpr (fun b => D.version (atom A b))
  refine Eq.trans ?_ ((count_bias D (atom A) (atom_disjoint A) j (fun v => g (rebuild v))).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hv] with ω h
    rw [h j,rebuild_eq A (D.N ω) (fun b => D.count (atom A b) ω) h]
  · rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_congr_fun (atom A j).measurable
    intro p hp
    apply lintegral_congr_ae
    filter_upwards [hv] with ω h
    rw [rebuild_add A (D.N ω) (fun b => D.count (atom A b) ω) h j hp]

theorem finite_insertion (i : ι) {g : (ι → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, D.N ω (A i).carrier * g (readings A (D.N ω)) ∂P) =
      ∫⁻ p in (A i).carrier, ∫⁻ ω, g (readings A (D.N ω + Measure.dirac p)) ∂P
        ∂intensity a := by
  let C := fun b : {b : ι → Prop // b i} => (atom A b.val).carrier
  have hm (b) : MeasurableSet (C b) := (atom A b.val).measurable
  have hd : Pairwise (fun b c => Disjoint (C b) (C c)) :=
    fun _ _ h => atom_disjoint A (Subtype.val_injective.ne h)
  have hν : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have hv := hg.comp ((readings_meas A).comp hν)
  have hmass (ω : Ω) : D.N ω (A i).carrier = ∑' b, D.N ω (C b) := by
    rw [split_window A i]
    exact measure_iUnion hd hm
  simp_rw [hmass,← ENNReal.tsum_mul_right]
  rw [split_window A i,lintegral_iUnion hm hd]
  rw [lintegral_tsum (f := fun b ω => D.N ω (C b) * g (readings A (D.N ω)))
    (fun b => ((D.eval _ (hm b)).mul hv).aemeasurable)]
  exact tsum_congr fun b => cell_integral D A b.val g

end Cells

/-- An identity for arbitrary measures on records, before imposing any
count version. The sigma-finite exhaustion recovers every evaluation exactly,
including the evaluations of the edited record. -/
theorem record_ext (a : Index) {Q R : Measure (Measure Point)} [IsFiniteMeasure Q]
    (h : ∀ (J : Finset (Window a)),
      Q.map (readings (fun j : ↥J => j.val)) = R.map (readings (fun j : ↥J => j.val))) :
    Q = R := by
  let V := readings (id : Window a → Window a)
  have hm : Measurable V := readings_meas _
  have he : Q.map V = R.map V := by
    apply IsProjectiveLimit.unique (P := fun J : Finset (Window a) =>
      Q.map (readings (fun j : ↥J => j.val)))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) hm]
      rfl
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) hm]
      exact (h J).symm
  have hle : (inferInstance : MeasurableSpace (Measure Point)) ≤
      MeasurableSpace.comap V inferInstance := by
    refine iSup₂_le fun S hS => ?_
    intro U hU
    obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
    let A (n : ℕ) : Window a := ⟨S ∩ spanningSets (intensity a) n,
      hS.inter (measurableSet_spanningSets _ _),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
    let f (x : Window a → ℝ≥0∞) := ⨆ n, x (A n)
    have hf : Measurable f := Measurable.iSup fun n => measurable_pi_apply (A n)
    refine MeasurableSpace.measurableSet_comap.mpr ⟨f ⁻¹' T,hf hT,?_⟩
    have hi : Monotone (fun n => (A n).carrier) :=
      fun _ _ hn => inter_subset_inter_right _ (monotone_spanningSets _ hn)
    have hu : (⋃ n, (A n).carrier) = S := by
      simp only [A,← inter_iUnion,iUnion_spanningSets,inter_univ]
    ext ν
    have hv : ν S = f (V ν) := by
      have e := hi.measure_iUnion (μ := ν)
      rw [hu] at e
      exact e
    exact iff_of_eq (congrArg (· ∈ T) hv.symm)
  ext S hS
  obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hle _ hS)
  rw [← Measure.map_apply hm hT,he,Measure.map_apply hm hT]

def edited (z : Point × Ω) := D.N z.2 + Measure.dirac z.1

theorem edited_meas : Measurable (edited D) :=
  ((Measure.measurable_of_measurable_coe _ D.eval).comp measurable_snd).add
    (Measure.measurable_dirac.comp measurable_fst)

theorem finite_test (B : Window a) {ι : Type} [Fintype ι] (C : ι → Window a)
    {g : (ι → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, D.N ω B.carrier * g (readings C (D.N ω)) ∂P) =
      ∫⁻ p in B.carrier, ∫⁻ ω, g (readings C (D.N ω + Measure.dirac p)) ∂P
        ∂intensity a := by
  let A : Option ι → Window a := fun i => i.elim B C
  let f (x : Option ι → ℝ≥0∞) := g (fun i => x (some i))
  have h : Measurable f := hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (some i))
  exact finite_insertion D A none h

/-- Unnormalized size bias on the whole record. In particular the test
windows may straddle the edge of the insertion region or lie outside it. -/
theorem insertion_law (B : Window a) :
    (((intensity a).restrict B.carrier).prod P).map (edited D) =
      (P.map D.N).withDensity (fun ν => ν B.carrier) := by
  have : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    isFiniteMeasure_restrict.mpr B.finite
  have hν : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  apply record_ext a
  intro J
  let C := fun j : ↥J => j.val
  ext S hS
  let g := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have hm : Measurable (fun ν => g (readings C ν)) := hg.comp (readings_meas C)
  have hval := Measure.measurable_coe B.measurable
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS]
  change (∫⁻ x, g x ∂Measure.map (readings C) _) = ∫⁻ x, g x ∂Measure.map (readings C) _
  rw [lintegral_map hg (readings_meas C),lintegral_map hg (readings_meas C),
    lintegral_map hm (edited_meas D),lintegral_prod (fun z => g (readings C (edited D z))) (hm.comp (edited_meas D)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hval hm,lintegral_map (hval.mul hm) hν]
  exact (finite_test D B C hg).symm

theorem insertion_test (B : Window a) {g : Measure Point → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, D.N ω B.carrier * g (D.N ω) ∂P) =
      ∫⁻ p in B.carrier, ∫⁻ ω, g (D.N ω + Measure.dirac p) ∂P ∂intensity a := by
  have h : (∫⁻ ν, g ν ∂(((intensity a).restrict B.carrier).prod P).map (edited D)) =
      ∫⁻ ν, g ν ∂(P.map D.N).withDensity (fun ν => ν B.carrier) :=
    congrArg (fun Q => ∫⁻ ν, g ν ∂Q) (insertion_law D B)
  have hm := Measure.measurable_coe B.measurable
  have hν : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  rw [lintegral_map hg (edited_meas D),lintegral_prod (fun z => g (edited D z)) (hg.comp (edited_meas D)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hg,lintegral_map (hm.mul hg) hν] at h
  exact h.symm

/-- Keep a finite kernel on every sample, using zero only when the actual
window mass is infinite. This exception is null by the count version. -/
def tagged (B : Window a) (ω : Ω) : Measure (Point × Measure Point) :=
  if D.N ω B.carrier ≠ ∞ then
    ((D.N ω).restrict B.carrier).map (fun p => (p,D.N ω)) else 0

theorem tagged_finite (B : Window a) (ω : Ω) : IsFiniteMeasure (tagged D B ω) := by
  unfold tagged
  split
  · next h =>
    have : IsFiniteMeasure ((D.N ω).restrict B.carrier) := isFiniteMeasure_restrict.mpr h
    infer_instance
  · infer_instance

theorem tagged_rect (B : Window a) {S : Set Point} {T : Set (Measure Point)}
    (hs : MeasurableSet S) (ht : MeasurableSet T) (ω : Ω) (hi : D.N ω B.carrier ≠ ∞) :
    tagged D B ω (S ×ˢ T) = (D.N ⁻¹' T).indicator (fun w => D.N w (S ∩ B.carrier)) ω := by
  rw [tagged,ite_eq_left hi,Measure.map_apply measurable_prodMk_right (hs.prod ht)]
  by_cases h : D.N ω ∈ T
  · have he : (fun p : Point => (p,D.N ω)) ⁻¹' (S ×ˢ T) = S := by
      ext p
      simp [h]
    rw [he,Measure.restrict_apply hs,indicator_of_mem (show ω ∈ D.N ⁻¹' T from h)]
  · have he : (fun p : Point => (p,D.N ω)) ⁻¹' (S ×ˢ T) = ∅ := by
      ext p
      simp [h]
    rw [he,measure_empty,indicator_of_notMem (show ω ∉ D.N ⁻¹' T from h)]

theorem tagged_meas (B : Window a) : Measurable (tagged D B) := by
  have : ∀ ω, IsFiniteMeasure (tagged D B ω) := tagged_finite D B
  have hm : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have h (S : Set Point) (T : Set (Measure Point)) (hs : MeasurableSet S) (ht : MeasurableSet T) :
      Measurable (fun ω => tagged D B ω (S ×ˢ T)) := by
    let G := {ω | D.N ω B.carrier ≠ ∞}
    have hG : MeasurableSet G :=
      (measurableSet_eq_fun (D.eval _ B.measurable) measurable_const).compl
    have he : (fun ω => tagged D B ω (S ×ˢ T)) =
        G.indicator ((D.N ⁻¹' T).indicator (fun w => D.N w (S ∩ B.carrier))) := by
      funext ω
      by_cases hi : ω ∈ G
      · rw [indicator_of_mem hi]
        exact tagged_rect D B hs ht ω hi
      · have hh : ¬ D.N ω B.carrier ≠ ∞ := hi
        simp [indicator_of_notMem hi,tagged,hh]
    rw [he]
    exact ((D.eval _ (hs.inter B.measurable)).indicator (hm ht)).indicator hG
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨S,hs,T,ht,rfl⟩
    exact h S T hs ht
  · simpa only [univ_prod_univ] using h univ univ MeasurableSet.univ MeasurableSet.univ

theorem window_finite (B : Window a) : ∀ᵐ ω ∂P, D.N ω B.carrier ≠ ∞ := by
  filter_upwards [D.version B] with ω hw
  rw [hw]
  exact ENNReal.natCast_ne_top _

/-- The distinguished point is retained in both records. -/
theorem joint_insertion (B : Window a) :
    (((intensity a).restrict B.carrier).prod P).map (fun z => (z.1,edited D z)) =
      P.bind (tagged D B) := by
  have : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    isFiniteMeasure_restrict.mpr B.finite
  have hm : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  apply Measure.ext_prod
  intro S T hs ht
  let W : Window a := ⟨S ∩ B.carrier,hs.inter B.measurable,
    ne_top_of_le_ne_top B.finite (measure_mono inter_subset_right)⟩
  have he : (fun z : Point × Ω => (z.1,edited D z)) ⁻¹' (S ×ˢ T) =
      edited D ⁻¹' T ∩ (S ×ˢ univ) := by
    ext z
    simp [and_comm]
  rw [Measure.map_apply (measurable_fst.prodMk (edited_meas D)) (hs.prod ht),he,
    ← Measure.restrict_apply (edited_meas D ht),← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict hs,← Measure.map_apply (edited_meas D) ht,
    Measure.bind_apply (hs.prod ht) (tagged_meas D B).aemeasurable]
  change (((intensity a).restrict W.carrier).prod P).map (edited D) T = _
  rw [insertion_law D W,withDensity_apply _ ht,
    setLIntegral_map ht (Measure.measurable_coe W.measurable) hm,← lintegral_indicator (hm ht)]
  apply lintegral_congr_ae
  filter_upwards [window_finite D B] with ω hw using (tagged_rect D B hs ht ω hw).symm

/-- Finite-window Mecke formula for every nonnegative jointly measurable
test, allowing dependence on the entire record outside the window. -/
theorem mecke (B : Window a) {g : Point × Measure Point → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, ∫⁻ p in B.carrier, g (p,D.N ω) ∂D.N ω ∂P) =
      ∫⁻ p in B.carrier, ∫⁻ ω, g (p,D.N ω + Measure.dirac p) ∂P ∂intensity a := by
  have hm := measurable_fst.prodMk (edited_meas D)
  have h : (∫⁻ z, g z ∂(((intensity a).restrict B.carrier).prod P).map
        (fun z => (z.1,edited D z))) = ∫⁻ z, g z ∂P.bind (tagged D B) :=
    congrArg (fun Q => ∫⁻ z, g z ∂Q) (joint_insertion D B)
  rw [lintegral_map hg hm,lintegral_prod (fun z => g (z.1,edited D z)) (hg.comp hm).aemeasurable,
    Measure.lintegral_bind (tagged_meas D B).aemeasurable hg.aemeasurable] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr_ae
  filter_upwards [window_finite D B] with ω hw
  rw [tagged,ite_eq_left hw,lintegral_map hg measurable_prodMk_right]

/-- Distribution of the independently sampled point on a non-null window. -/
def pointLaw (B : Window a) :=
  (intensity a B.carrier)⁻¹ • (intensity a).restrict B.carrier

theorem pointLaw_prob (B : Window a) (hB : 0 < intensity a B.carrier) :
    IsProbabilityMeasure (pointLaw B) := by
  constructor
  rw [pointLaw,FunLike.coe_smul, Pi.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hB.ne' B.finite]

/-- Size bias on the *whole* measurable record. The input law is a product
of the normalized intensity and the original sample law. -/
theorem insertion_density (B : Window a) (hB : 0 < intensity a B.carrier) :
    IsProbabilityMeasure (pointLaw B) ∧
    ((pointLaw B).prod P).map (edited D) =
      (P.map D.N).withDensity (fun ν => ν B.carrier / intensity a B.carrier) := by
  refine ⟨pointLaw_prob B hB,?_⟩
  have he : (fun ν : Measure Point => ν B.carrier / intensity a B.carrier) =
      (intensity a B.carrier)⁻¹ • (fun ν : Measure Point => ν B.carrier) := by
    funext ν
    rw [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he,withDensity_smul _ (Measure.measurable_coe B.measurable),pointLaw,
    Measure.prod_smul_left,Measure.map_smul _ (edited_meas D).aemeasurable,insertion_law D B]

theorem insertion_ac (B : Window a) (hB : 0 < intensity a B.carrier) :
    ((pointLaw B).prod P).map (edited D) ≪ P.map D.N := by
  rw [(insertion_density D B hB).2]
  exact withDensity_absolutelyContinuous _ _

/-- Transfer a property of measurable records, not a property of an
arbitrary filtered realization. The point is quantified first. -/
theorem insertion_ae (B : Window a) {G : Measure Point → Prop}
    (hm : MeasurableSet {ν | G ν}) (hg : ∀ᵐ ω ∂P, G (D.N ω)) :
    ∀ᵐ p ∂(intensity a).restrict B.carrier, ∀ᵐ ω ∂P, G (D.N ω + Measure.dirac p) := by
  have hn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have h : ∀ᵐ ν ∂P.map D.N, G ν := (ae_map_iff hn.aemeasurable hm).mpr hg
  have ha : ∀ᵐ ν ∂(((intensity a).restrict B.carrier).prod P).map (edited D), G ν := by
    rw [insertion_law D B]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  exact Measure.ae_ae_of_ae_prod (p := fun z => G (edited D z))
    (ae_of_ae_map (edited_meas D).aemeasurable ha)

theorem insertion_ae_all {G : Measure Point → Prop}
    (hm : MeasurableSet {ν | G ν}) (hg : ∀ᵐ ω ∂P, G (D.N ω)) :
    ∀ᵐ p ∂intensity a, ∀ᵐ ω ∂P, G (D.N ω + Measure.dirac p) := by
  let A (n : ℕ) : Window a := ⟨spanningSets (intensity a) n,
    measurableSet_spanningSets _ _,(measure_spanningSets_lt_top _ _).ne⟩
  have hs (n : ℕ) := (ae_restrict_iff' (A n).measurable).mp (insertion_ae D (A n) hm hg)
  filter_upwards [ae_all_iff.mpr hs] with p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
  exact hp n hn

end Insertion
end Unified.Theory11

#check Unified.Theory11.Insertion.poisson_step
#print axioms Unified.Theory11.Insertion.poisson_step
#check Unified.Theory11.Insertion.raiseCount
#print axioms Unified.Theory11.Insertion.raiseCount
#check Unified.Theory11.Insertion.raise_inj
#print axioms Unified.Theory11.Insertion.raise_inj
#check Unified.Theory11.Insertion.pi_step
#print axioms Unified.Theory11.Insertion.pi_step
#check Unified.Theory11.Insertion.pi_size_bias
#print axioms Unified.Theory11.Insertion.pi_size_bias
#check Unified.Theory11.Insertion.count_bias
#print axioms Unified.Theory11.Insertion.count_bias
#check Unified.Theory11.Insertion.readings
#print axioms Unified.Theory11.Insertion.readings
#check Unified.Theory11.Insertion.readings_meas
#print axioms Unified.Theory11.Insertion.readings_meas
#check Unified.Theory11.Insertion.split_window
#print axioms Unified.Theory11.Insertion.split_window
#check Unified.Theory11.Insertion.rebuild
#print axioms Unified.Theory11.Insertion.rebuild
#check Unified.Theory11.Insertion.rebuild_eq
#print axioms Unified.Theory11.Insertion.rebuild_eq
#check Unified.Theory11.Insertion.rebuild_add
#print axioms Unified.Theory11.Insertion.rebuild_add
#check Unified.Theory11.Insertion.cell_integral
#print axioms Unified.Theory11.Insertion.cell_integral
#check Unified.Theory11.Insertion.finite_insertion
#print axioms Unified.Theory11.Insertion.finite_insertion
#check Unified.Theory11.Insertion.record_ext
#print axioms Unified.Theory11.Insertion.record_ext
#check Unified.Theory11.Insertion.edited
#print axioms Unified.Theory11.Insertion.edited
#check Unified.Theory11.Insertion.edited_meas
#print axioms Unified.Theory11.Insertion.edited_meas
#check Unified.Theory11.Insertion.finite_test
#print axioms Unified.Theory11.Insertion.finite_test
#check Unified.Theory11.Insertion.insertion_law
#print axioms Unified.Theory11.Insertion.insertion_law
#check Unified.Theory11.Insertion.insertion_test
#print axioms Unified.Theory11.Insertion.insertion_test
#check Unified.Theory11.Insertion.tagged
#print axioms Unified.Theory11.Insertion.tagged
#check Unified.Theory11.Insertion.tagged_finite
#print axioms Unified.Theory11.Insertion.tagged_finite
#check Unified.Theory11.Insertion.tagged_rect
#print axioms Unified.Theory11.Insertion.tagged_rect
#check Unified.Theory11.Insertion.tagged_meas
#print axioms Unified.Theory11.Insertion.tagged_meas
#check Unified.Theory11.Insertion.window_finite
#print axioms Unified.Theory11.Insertion.window_finite
#check Unified.Theory11.Insertion.joint_insertion
#print axioms Unified.Theory11.Insertion.joint_insertion
#check Unified.Theory11.Insertion.mecke
#print axioms Unified.Theory11.Insertion.mecke
#check Unified.Theory11.Insertion.pointLaw
#print axioms Unified.Theory11.Insertion.pointLaw
#check Unified.Theory11.Insertion.pointLaw_prob
#print axioms Unified.Theory11.Insertion.pointLaw_prob
#check Unified.Theory11.Insertion.insertion_density
#print axioms Unified.Theory11.Insertion.insertion_density
#check Unified.Theory11.Insertion.insertion_ac
#print axioms Unified.Theory11.Insertion.insertion_ac
#check Unified.Theory11.Insertion.insertion_ae
#print axioms Unified.Theory11.Insertion.insertion_ae
#check Unified.Theory11.Insertion.insertion_ae_all
#print axioms Unified.Theory11.Insertion.insertion_ae_all
