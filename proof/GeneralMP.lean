import CountMeansMP
import Mathlib.MeasureTheory.Function.Floor
import Unified.Theory11.Mecke
/- Extends the ordinary Unified.Theory11.Mecke finite-pattern argument to
arbitrary sigma-finite intensities, with atoms allowed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Unified.Theory11.Insertion (raiseCount pi_size_bias)
namespace TakeoverMP.General
open Classical
variable {E : Type} [MeasurableSpace E]

structure Window (a : Measure E) where
  carrier : Set E
  measurable : MeasurableSet carrier
  finite : a carrier ≠ ∞

variable {a : Measure E} {P : Measure (Measure E)} [IsProbabilityMeasure P]

def readNat (A : Window a) (ν : Measure E) := ⌊(ν A.carrier).toReal⌋₊

-- Definition by the usual finite-dimensional distributions on disjoint windows.
structure PRM (a : Measure E) (P : Measure (Measure E)) : Prop where
  version : ∀ A : Window a, ∀ᵐ ν ∂P, ν A.carrier = (readNat A ν : ℝ≥0∞)
  law : ∀ A : Window a, P.map (readNat A) = poissonMeasure (a A.carrier).toNNReal
  disjoint : ∀ n (A : Fin n → Window a),
    Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier) →
    iIndepFun (fun i => readNat (A i)) P

variable (D : PRM a P)
theorem read_meas (A : Window a) : Measurable (readNat A) :=
  (Measure.measurable_coe A.measurable).ennreal_toReal.nat_floor

section BiasPhase
section Cells
variable {ι : Type} [Fintype ι]
variable (A : ι → Window a)
omit [IsProbabilityMeasure P] in
include D in
theorem disjointCounts (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => readNat (A i)) P := by
  let e := Fintype.equivFin ι
  have h := D.disjoint _ (fun j => A (e.symm j)) (fun _ _ hn => hd (e.symm.injective.ne hn))
  simpa using h.precomp e.injective

def atom (b : ι → Prop) : Window a where
  carrier := (⋃ i, (A i).carrier) ∩ ⋂ i, {p | p ∈ (A i).carrier ↔ b i}
  measurable := by
    refine (MeasurableSet.iUnion fun i => (A i).measurable).inter
      (MeasurableSet.iInter fun i => ?_)
    by_cases h : b i
    · simpa only [h,iff_true,ofPred_mem_eq] using (A i).measurable
    simp only [h,iff_false]
    exact (A i).measurable.compl
  finite := by
    refine ne_top_of_le_ne_top ?_ ((measure_mono inter_subset_left).trans (measure_iUnion_le _))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).finite

theorem atom_disjoint :
    Pairwise (fun b c => Disjoint (atom A b).carrier (atom A c).carrier) := by
  intro b c hbc
  apply disjoint_left.mpr
  intro p hb hc
  exact hbc (funext fun i => propext
    ((show p ∈ (A i).carrier ↔ b i from mem_iInter.mp hb.2 i).symm.trans (mem_iInter.mp hc.2 i)))


omit [IsProbabilityMeasure P] in
include D in
theorem count_bias (A : ι → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier))
    (j : ι) (f : (ι → ℕ) → ℝ≥0∞) :
    (∫⁻ ω, (readNat (A j) ω : ℝ≥0∞) * f (fun i => readNat (A i) ω) ∂P) =
      a (A j).carrier * ∫⁻ ω, f (raiseCount j (fun i => readNat (A i) ω)) ∂P := by
  let V := fun ω i => readNat (A i) ω
  have hm : Measurable V := measurable_pi_iff.mpr fun i => read_meas _
  have hl : P.map V = Measure.pi (fun i => poissonMeasure (a (A i).carrier).toNNReal) := by
    unfold V
    rw [(disjointCounts D A hd).map_fun_eq_pi_map
      (fun i => (read_meas _).aemeasurable)]
    simp only [D.law]
  have h := pi_size_bias (fun i => (a (A i).carrier).toNNReal) j f
  rw [← hl,lintegral_map (measurable_of_countable (fun v => (v j : ℝ≥0∞) * f v)) hm,
    lintegral_map (measurable_of_countable (fun v => f (raiseCount j v))) hm,
    ENNReal.coe_toNNReal (A j).finite] at h
  exact h

def readings (A : ι → Window a) (ν : Measure E) (i : ι) := ν (A i).carrier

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

theorem rebuild_eq (ν : Measure E) (v : (ι → Prop) → ℕ)
    (hv : ∀ b, ν (atom A b).carrier = v b) : readings A ν = rebuild v := by
  funext i
  unfold readings rebuild
  rw [split_window A i,measure_iUnion (fun _ _ h => atom_disjoint A (Subtype.val_injective.ne h))
    (fun b => (atom A b.val).measurable)]
  exact tsum_congr fun b => hv b.val

theorem rebuild_add (ν : Measure E) (v : (ι → Prop) → ℕ)
    (hv : ∀ b, ν (atom A b).carrier = v b) (j : ι → Prop) {p : E}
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

omit [IsProbabilityMeasure P] in
include D in
theorem cell_integral (j : ι → Prop) (g : (ι → ℝ≥0∞) → ℝ≥0∞) :
    (∫⁻ ω, ω (atom A j).carrier * g (readings A (ω)) ∂P) =
      ∫⁻ p in (atom A j).carrier, ∫⁻ ω, g (readings A (ω + Measure.dirac p)) ∂P
        ∂a := by
  have hv := ae_all_iff.mpr (fun b => D.version (atom A b))
  refine Eq.trans ?_ ((count_bias D (atom A) (atom_disjoint A) j (fun v => g (rebuild v))).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hv] with ω h
    rw [h j,rebuild_eq A (ω) (fun b => readNat (atom A b) ω) h]
  · rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_congr_fun (atom A j).measurable
    intro p hp
    apply lintegral_congr_ae
    filter_upwards [hv] with ω h
    rw [rebuild_add A (ω) (fun b => readNat (atom A b) ω) h j hp]

omit [IsProbabilityMeasure P] in
include D in
theorem finite_insertion (i : ι) {g : (ι → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, ω (A i).carrier * g (readings A (ω)) ∂P) =
      ∫⁻ p in (A i).carrier, ∫⁻ ω, g (readings A (ω + Measure.dirac p)) ∂P
        ∂a := by
  let C := fun b : {b : ι → Prop // b i} => (atom A b.val).carrier
  have hm (b) : MeasurableSet (C b) := (atom A b.val).measurable
  have hd : Pairwise (fun b c => Disjoint (C b) (C c)) :=
    fun _ _ h => atom_disjoint A (Subtype.val_injective.ne h)
  have hν : Measurable (id : Measure E → Measure E) := measurable_id
  have hv := hg.comp ((readings_meas A).comp hν)
  have hmass (ω : Measure E) : ω (A i).carrier = ∑' b, ω (C b) := by
    rw [split_window A i]
    exact measure_iUnion hd hm
  simp_rw [hmass,← ENNReal.tsum_mul_right]
  rw [split_window A i,lintegral_iUnion hm hd]
  rw [lintegral_tsum (f := fun b ω => ω (C b) * g (readings A (ω)))
    (fun b => ((Measure.measurable_coe (hm b)).mul hv).aemeasurable)]
  exact tsum_congr fun b => cell_integral D A b.val g

end Cells

/-- An identity for arbitrary measures on records, before imposing any
count version. The sigma-finite exhaustion recovers every evaluation exactly,
including the evaluations of the edited record. -/
theorem record_ext (a : Measure E) [SigmaFinite a] {Q R : Measure (Measure E)} [IsFiniteMeasure Q]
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
  have hle : (inferInstance : MeasurableSpace (Measure E)) ≤
      MeasurableSpace.comap V inferInstance := by
    refine iSup₂_le fun S hS => ?_
    intro U hU
    obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
    let A (n : ℕ) : Window a := ⟨S ∩ spanningSets (a) n,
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

def edited (z : E × Measure E) := (id : Measure E → Measure E) z.2 + Measure.dirac z.1

theorem edited_meas : Measurable (@edited E _) :=
  ((measurable_id).comp measurable_snd).add
    (Measure.measurable_dirac.comp measurable_fst)

omit [IsProbabilityMeasure P] in
include D in
theorem finite_test (B : Window a) {ι : Type} [Fintype ι] (C : ι → Window a)
    {g : (ι → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, ω B.carrier * g (readings C (ω)) ∂P) =
      ∫⁻ p in B.carrier, ∫⁻ ω, g (readings C (ω + Measure.dirac p)) ∂P
        ∂a := by
  let A : Option ι → Window a := fun i => i.elim B C
  let f (x : Option ι → ℝ≥0∞) := g (fun i => x (some i))
  have h : Measurable f := hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (some i))
  exact finite_insertion D A none h

/- Unnormalized size bias on the whole record. In particular the test
windows may straddle the edge of the insertion region or lie outside it. -/
variable [SigmaFinite a]
include D in
theorem insertion_law (B : Window a) :
    (((a).restrict B.carrier).prod P).map (edited) =
      (P.map (id : Measure E → Measure E)).withDensity (fun ν => ν B.carrier) := by
  have : IsFiniteMeasure ((a).restrict B.carrier) :=
    isFiniteMeasure_restrict.mpr B.finite
  have hν : Measurable (id : Measure E → Measure E) := measurable_id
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
    lintegral_map hm (edited_meas),lintegral_prod (fun z => g (readings C (edited z))) (hm.comp (edited_meas)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hval hm,lintegral_map (hval.mul hm) hν]
  exact (finite_test D B C hg).symm


end BiasPhase
open TakeoverMP.Counts Unified.Theory14
variable [SigmaFinite a]
variable {n : ℕ} (W : Fin n → Window a)

def carriers (W : Fin n → Window a) (i : Fin n) := (W i).carrier

omit [SigmaFinite a] in
theorem bump (hd : Pairwise (fun i j => Disjoint (W i).carrier (W j).carrier))
    (i : Fin n) {p : E} (hp : p ∈ (W i).carrier) {ν : Measure E}
    (hv : ∀ j, ν (W j).carrier = (readNat (W j) ν : ℝ≥0∞)) :
    countVec (count (carriers W)) (ν + Measure.dirac p) =
      countVec (count (carriers W)) ν + Pi.single i 1 := by
  funext j
  change ⌊((ν + Measure.dirac p) (W j).carrier).toReal⌋₊ =
    readNat (W j) ν + (Pi.single i 1 : Fin n → ℕ) j
  rw [FunLike.coe_add, Pi.add_apply,hv j,Measure.dirac_apply' _ (W j).measurable]
  by_cases h : j = i
  · subst j
    rw [indicator_of_mem hp,Pi.single_eq_same]
    change ⌊((readNat (W i) ν : ℝ≥0∞) + 1).toReal⌋₊ = _
    rw [← Nat.cast_succ, ENNReal.toReal_natCast, Nat.floor_natCast]
  · have hn : p ∉ (W j).carrier := fun q => disjoint_left.mp (hd h) q hp
    simp [hn,Pi.single_eq_of_ne h]

include D in
theorem actualCells (hd : Pairwise (fun i j => Disjoint (W i).carrier (W j).carrier))
    (hp : ∀ i, 0 < a (W i).carrier) : Cells P a (carriers W) := by
  have me : Measurable (@addPoint E _) :=
    measurable_fst.add (Measure.measurable_dirac.comp measurable_snd)
  refine ⟨fun i => (W i).measurable,fun i j h => hd h,hp,fun i => (W i).finite,
    fun i => read_meas (W i), D.disjoint n W hd,fun i => D.law (W i),me,?_⟩
  intro i k B mB
  let S := (W i).carrier
  let K := countVec (count (carriers W))
  let A := K ⁻¹' {k + Pi.single i 1} ∩ B
  let C := (K ∘ (Prod.fst : Measure E × E → Measure E)) ⁻¹' {k} ∩ addPoint ⁻¹' B
  have mk : Measurable K := measurable_pi_iff.mpr (fun j => read_meas (W j))
  have mA : MeasurableSet A := (mk (measurableSet_singleton _)).inter mB
  have mC : MeasurableSet C := ((mk.comp measurable_fst) (measurableSet_singleton _)).inter (me mB)
  have mv := ae_all_iff.mpr fun j => D.version (W j)
  have step : (P.prod (a.restrict S)) C = ((a.restrict S).prod P).map edited A := by
    rw [Measure.map_apply edited_meas mA,Measure.prod_apply_symm mC,
      Measure.prod_apply (edited_meas mA)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=a) (W i).measurable] with p h
    apply measure_congr
    filter_upwards [mv] with ν hv
    change (K ν = k ∧ ν + Measure.dirac p ∈ B) ↔
      (K (ν + Measure.dirac p) = k + Pi.single i 1 ∧ ν + Measure.dirac p ∈ B)
    unfold K
    rw [bump W hd i h hv,add_left_inj]
  have den : (∫⁻ ν in A, ν S ∂P) = ((k i : ℝ≥0∞)+1) * P A := by
    rw [← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem mA,ae_restrict_of_ae mv] with ν h hv
    have eq : K ν = k + Pi.single i 1 := h.1
    have e : readNat (W i) ν = k i + 1 := by
      change K ν i = _
      rw [eq]
      simp
    exact (hv i).trans (by rw [e]; simp)
  change (P.prod ((a S)⁻¹ • a.restrict S)) C = (((k i : ℝ≥0∞)+1) / a S) * P A
  rw [Measure.prod_smul_right,smul_apply,smul_eq_mul,step]
  have ins : ((a.restrict S).prod P).map edited = P.withDensity (fun ν => ν S) := by
    simpa only [Measure.map_id] using insertion_law D (W i)
  rw [ins,withDensity_apply _ mA,den,div_eq_mul_inv]
  ac_rfl

include D in
theorem poisson_count_means_proof [StandardBorelSpace E]
    (hd : Pairwise (fun i j => Disjoint (W i).carrier (W j).carrier))
    (hp : ∀ i, 0 < a (W i).carrier)
    {F G : Measure E → ℝ} {b c : ℝ}
    (mf : Measurable F) (mg : Measurable G) (bf : ∀ ν, ‖F ν‖ ≤ b) (bg : ∀ ν, ‖G ν‖ ≤ c)
    (df : ∀ᵐ z ∂P.prod a, F (z.1 + Measure.dirac z.2) ≤ F z.1)
    (dg : ∀ᵐ z ∂P.prod a, G (z.1 + Measure.dirac z.2) ≤ G z.1) :
    let K := countVec (count (carriers W))
    let u := mean P (carriers W) F
    let w := mean P (carriers W) G
    (P[F | MeasurableSpace.comap K inferInstance] =ᵐ[P] u ∘ K) ∧
    (P[G | MeasurableSpace.comap K inferInstance] =ᵐ[P] w ∘ K) ∧
    Antitone u ∧ Antitone w ∧ 0 ≤ covariance (u ∘ K) (w ∘ K) P := by
  have H := actualCells D W hd hp
  exact ⟨project H mf bf,project H mg bg,poisson_count_means H mf mg bf bg df dg⟩

#print axioms insertion_law
#print axioms actualCells
#print axioms poisson_count_means_proof
end TakeoverMP.General
#print axioms TakeoverMP.General.poisson_count_means_proof
