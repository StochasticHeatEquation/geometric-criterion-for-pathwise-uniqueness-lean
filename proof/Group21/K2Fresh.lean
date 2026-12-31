import Group07.PlaneDriver
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {k : ℕ}

namespace FilteredPlane

/-- Finite windows and actual joint future observations. -/
abbrev Win := {S : Set Plane // MeasurableSet S ∧ planeArea S ≠ ∞}
abbrev Later (s : ℝ≥0) := {A : Win // ∀ z ∈ A.val, (s:ℝ) < z.1}

@[instance_reducible] def observations (c : Set Plane → Ω → ℕ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ A : Later s, MeasurableSpace.comap (c A.val.val) inferInstance

/-- Primitive finite-intensity PRM data, with separate past, future, and
independent-scattering hypotheses. No independence involving a join is assumed. -/
structure Raw (P : Measure Ω) (F : Filtration ℝ≥0 m) (k : ℕ) where
  N : Ω → Measure Plane
  eval : ∀ S, MeasurableSet S → Measurable (fun ω => N ω S)
  count : Set Plane → Ω → ℕ
  measurable : ∀ A : Win, Measurable (count A.val)
  version : ∀ A : Win, ∀ᵐ ω ∂P, N ω A.val = (count A.val ω : ℝ≥0∞)
  law : ∀ A : Win, P.map (count A.val) = poissonMeasure (countRate k A.val)
  disjoint : ∀ (n : ℕ) (A : Fin n → Win),
    Pairwise (fun i j => Disjoint (A i).val (A j).val) →
    iIndepFun (fun i => count (A i).val) P
  past : ∀ (s : ℝ≥0) (A : Win), (∀ z ∈ A.val, z.1 ≤ s) → Measurable[F s] (count A.val)
  future : ∀ s, Indep (F s) (observations count s) P

private theorem join_left {a b c : MeasurableSpace Ω}
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (h : Indep a (b ⊔ c) P) (g : Indep b c P) : Indep (a ⊔ b) c P := by
  let p : Set (Set Ω) := {U | ∃ V W, MeasurableSet[a] V ∧ MeasurableSet[b] W ∧ V ∩ W = U}
  have hp : IsPiSystem p := by
    rintro _ ⟨V,W,hV,hW,rfl⟩ _ ⟨X,Y,hX,hY,rfl⟩ _
    exact ⟨V ∩ X,W ∩ Y,hV.inter hX,hW.inter hY,by ext; simp only [mem_inter_iff]; tauto⟩
  have ep : a ⊔ b = MeasurableSpace.generateFrom p := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact fun V hV => MeasurableSpace.measurableSet_generateFrom
          (show V ∈ p from ⟨V,univ,hV,MeasurableSet.univ,inter_univ V⟩)
      · exact fun W hW => MeasurableSpace.measurableSet_generateFrom
          (show W ∈ p from ⟨univ,W,MeasurableSet.univ,hW,univ_inter W⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨V,W,hV,hW,rfl⟩
      exact (show MeasurableSet[a ⊔ b] V from (le_sup_left : a ≤ a ⊔ b) V hV).inter
        (show MeasurableSet[a ⊔ b] W from (le_sup_right : b ≤ a ⊔ b) W hW)
  have ec : c = MeasurableSpace.generateFrom {U | MeasurableSet[c] U} := by
    apply le_antisymm
    · intro U hu
      exact MeasurableSpace.measurableSet_generateFrom
        (show U ∈ {V | MeasurableSet[c] V} from hu)
    · exact MeasurableSpace.generateFrom_le fun _ hu => hu
  refine IndepSets.indep (sup_le ha hb) hc hp (fun _ hx _ hy _ => MeasurableSet.inter hx hy)
    ep ec ((IndepSets_iff _ _ _).mpr ?_)
  rintro _ U ⟨V,W,hV,hW,rfl⟩ hU
  have h₁ : MeasurableSet[b ⊔ c] W := (le_sup_left : b ≤ b ⊔ c) W hW
  have h₂ : MeasurableSet[b ⊔ c] U := (le_sup_right : c ≤ b ⊔ c) U hU
  rw [inter_assoc, (Indep_iff _ _ _).mp h V _ hV (h₁.inter h₂),
    (Indep_iff _ _ _).mp g W U hW hU,(Indep_iff _ _ _).mp h V W hV h₁,mul_assoc]

omit [IsProbabilityMeasure P] in
private theorem measurable_version [F.IsComplete P] {s : ℝ≥0} {a : MeasurableSpace Ω}
    (hle : F s ≤ a) {f g : Ω → ℕ} (hg : Measurable[a] g)
    (he : f =ᵐ[P] g) : Measurable[a] f := by
  intro B hB
  have hs : (f ⁻¹' B) =ᵐ[P] (g ⁻¹' B) := he.mono fun ω hw => by simp [hw]
  rw [← symmDiff_symmDiff_cancel_left (g ⁻¹' B) (f ⁻¹' B)]
  exact (hg hB).symmDiff (hle _ (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr hs.symm) s))

variable {ι : Type} [Fintype ι] (A : ι → Win) (s : ℝ≥0)

/-- Atoms of the finite Boolean partition of the *future* pieces. -/
private def cell (q : ι → Bool) : Win where
  val := {x : Plane | (s:ℝ) < x.1 ∧ (∃ i, x ∈ (A i).val) ∧ ∀ i, x ∈ (A i).val ↔ q i = true}
  property := by
    constructor
    · have he : {x : Plane | (s:ℝ) < x.1 ∧ (∃ i, x ∈ (A i).val) ∧ ∀ i, x ∈ (A i).val ↔ q i = true} =
          {x : Plane | (s:ℝ) < x.1} ∩ ((⋃ i, (A i).val) ∩ ⋂ i, (if q i then (A i).val else (A i).valᶜ)) := by
        ext x
        simp only [mem_inter_iff,mem_iUnion,mem_iInter,mem_ofPred_eq]
        refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
        cases q i <;> simp
      rw [he]
      refine (measurableSet_lt measurable_const measurable_fst).inter
        ((MeasurableSet.iUnion fun i => (A i).property.1).inter (MeasurableSet.iInter ?_))
      intro i
      split
      · exact (A i).property.1
      · exact (A i).property.1.compl
    · refine ne_top_of_le_ne_top (b:=∑ i, planeArea (A i).val)
        (ENNReal.sum_ne_top.mpr fun i _ => (A i).property.2) ?_
      refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le planeArea (fun i => (A i).val))
      exact fun _ h => mem_iUnion.mpr h.2.1

private theorem cell_disj : Pairwise (fun p q => Disjoint (cell A s p).val (cell A s q).val) := by
  intro p q h
  refine disjoint_left.mpr fun x hx hy => h (funext fun i => ?_)
  simpa using (hx.2.2 i).symm.trans (hy.2.2 i)

private def early (W : Win) (s : ℝ≥0) : Win :=
  ⟨W.val ∩ {x : Plane | x.1 ≤ (s:ℝ)}, W.property.1.inter
    (measurableSet_le measurable_fst measurable_const),
    ne_top_of_le_ne_top W.property.2 (measure_mono inter_subset_left)⟩

variable (D : Raw P F k)

private abbrev obs (W : Win) : MeasurableSpace Ω :=
  MeasurableSpace.comap (D.count W.val) inferInstance

omit [IsProbabilityMeasure P] in
private theorem scatter (B : ι → Win)
    (h : Pairwise (fun i j => Disjoint (B i).val (B j).val)) :
    iIndep (fun i => obs D (B i)) P := by
  let e := Fintype.equivFin ι
  have hi := (D.disjoint _ (B ∘ e.symm)
    (fun _ _ hij => h (e.symm.injective.ne hij))).precomp e.injective
  change iIndepFun (fun i => D.count (B i).val) P
  simpa only [Function.comp_apply,e.symm_apply_apply] using hi

omit [IsProbabilityMeasure P] in
private theorem scatter_cells [DecidableEq ι] (S : Win)
    (hd : ∀ i, Disjoint (A i).val S.val) :
    Indep (⨆ q, obs D (cell A s q)) (obs D S) P := by
  let B : Option (ι → Bool) → Win := fun j => Option.elim j S (cell A s)
  have hh (q) : Disjoint (cell A s q).val S.val := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := hx.2.1
    exact disjoint_left.mp (hd i) hi hy
  have h : Pairwise (fun i j => Disjoint (B i).val (B j).val) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (hh _).symm
    · exact hh _
    · exact cell_disj A s (fun he => hij (congrArg some he))
  let U : Set (Option (ι → Bool)) := Set.range some
  have hd' : Disjoint U {none} := by
    apply disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ h
    change some q = (none : Option (ι → Bool)) at h
    cases h
  have hi := indep_iSup_of_disjoint (fun i => (D.measurable (B i)).comap_le)
    (scatter D B h) hd'
  refine indep_of_indep_of_le hi (iSup_le fun q => ?_) ?_
  · exact le_iSup₂_of_le (some q) (show some q ∈ U from ⟨q,rfl⟩) le_rfl
  · exact le_iSup₂_of_le none (mem_singleton none) le_rfl

omit [IsProbabilityMeasure P] in
private theorem split_count [DecidableEq ι] (i : ι) :
    D.count (A i).val =ᵐ[P] fun ω => D.count (early (A i) s).val ω +
      ∑ q : ι → Bool, if q i then D.count (cell A s q).val ω else 0 := by
  classical
  let U := fun q : ι → Bool => if q i then (cell A s q).val else (∅ : Set Plane)
  have hu (q) : U q ⊆ (cell A s q).val := by unfold U; split <;> simp
  have hd : Pairwise (Function.onFun Disjoint U) :=
    fun p q h => (cell_disj A s h).mono (hu p) (hu q)
  have hm (q) : MeasurableSet (U q) := by
    unfold U
    split
    · exact (cell A s q).property.1
    · exact MeasurableSet.empty
  have hs : Disjoint (early (A i) s).val (⋃ q, U q) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨q,hq⟩ := mem_iUnion.mp hy
    exact (not_lt_of_ge hx.2) (hu q hq).1
  have he : (A i).val = (early (A i) s).val ∪ ⋃ q, U q := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt x.1 (s:ℝ) with ht|ht
      · exact Or.inl ⟨hx,ht⟩
      · let q := fun j => decide (x ∈ (A j).val)
        refine Or.inr (mem_iUnion.mpr ⟨q,?_⟩)
        rw [show U q = (cell A s q).val from ite_eq_left (by simp [q,hx])]
        exact ⟨ht,⟨i,hx⟩,fun j => by simp [q]⟩
    · rintro (hx | hx)
      · exact hx.1
      · obtain ⟨q,hq⟩ := mem_iUnion.mp hx
        have hm' := hu q hq
        apply (hm'.2.2 i).mpr
        by_contra hh
        simp [U,hh] at hq
  filter_upwards [D.version (A i), D.version (early (A i) s),
    ae_all_iff.mpr (fun q => D.version (cell A s q))] with ω h₁ h₂ h₃
  apply (Nat.cast_injective (R:=ℝ≥0∞))
  rw [← h₁,he,measure_union hs (MeasurableSet.iUnion hm),measure_iUnion hd hm,tsum_fintype,
    h₂,Nat.cast_add,Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q i = true <;> simp [U,hq,h₃]

private theorem join_finite [F.IsComplete P] [DecidableEq ι]
    (S : Win) (hS : ∀ z ∈ S.val, (s:ℝ) < z.1)
    (hd : ∀ i, Disjoint (A i).val S.val) :
    Indep (F s ⊔ ⨆ i, obs D (A i)) (obs D S) P := by
  let G (r : ℝ≥0) := ⨆ q, obs D (cell A r q)
  have hg : G s ≤ m := iSup_le fun q => (D.measurable (cell A s q)).comap_le
  have hG : G s ⊔ obs D S ≤ observations D.count s := by
    refine sup_le (iSup_le fun q => ?_) ?_
    · exact le_iSup (fun B : Later s => obs D B.val) ⟨cell A s q,fun _ hz => hz.1⟩
    · exact le_iSup (fun B : Later s => obs D B.val) ⟨S,hS⟩
  have hi := join_left (F.le s) hg (D.measurable S).comap_le
    (indep_of_indep_of_le (D.future s) le_rfl hG) (scatter_cells A s D S hd)
  refine indep_of_indep_of_le hi (sup_le le_sup_left (iSup_le fun i => ?_)) le_rfl
  have hp : Measurable[F s ⊔ G s] (D.count (early (A i) s).val) :=
    (D.past s (early (A i) s) (fun _ h => h.2)).mono le_sup_left le_rfl
  have hq (q) : Measurable[F s ⊔ G s] (D.count (cell A s q).val) :=
    Measurable.of_comap_le (le_trans (le_iSup (fun q => obs D (cell A s q)) q) le_sup_right)
  refine (measurable_version (F:=F) (s:=s) le_sup_left (hp.add ?_)
    (split_count A s D i)).comap_le
  apply Finset.measurable_fun_sum
  intro q _
  by_cases h : q i = true
  · simpa only [h, ite_true] using hq q
  · simp only [ite_eq_right h]
    exact measurable_const

/-- A future count is independent of the join of the past with *all*
disjoint finite observations. The disjoint observations can overlap each other. -/
theorem Raw.fresh [F.IsComplete P] (s : ℝ≥0) (S : Set Plane)
    (ms : MeasurableSet S) (fs : planeArea S ≠ ∞)
    (hs : ∀ z ∈ S, (s:ℝ) < z.1) :
    Indep (countInfo F D.count s S) (MeasurableSpace.comap (D.count S) inferInstance) P := by
  classical
  let I := {R : Set Plane // MeasurableSet R ∧ planeArea R ≠ ∞ ∧ Disjoint R S}
  let W (i : I) : Win := ⟨i.val,i.property.1,i.property.2.1⟩
  let B (K : Finset I) := F s ⊔ ⨆ i : ↥K, obs D (W i.val)
  have hb (K : Finset I) : B K ≤ m :=
    sup_le (F.le s) (iSup_le fun i => (D.measurable (W i.val)).comap_le)
  have hm : Monotone B := by
    intro K L h
    refine sup_le_sup_left (iSup_le fun i => ?_) _
    exact le_iSup (fun j : ↥L => obs D (W j.val)) ⟨i.val,h i.property⟩
  have hi (K : Finset I) : Indep (B K) (obs D ⟨S,ms,fs⟩) P :=
    join_finite (fun i : ↥K => W i.val) s D ⟨S,ms,fs⟩ hs (fun i => i.val.property.2.2)
  have hj := indep_iSup_of_monotone hi hb (D.measurable ⟨S,ms,fs⟩).comap_le hm
  refine indep_of_indep_of_le hj (sup_le ?_ (iSup_le fun i => ?_)) le_rfl
  · exact le_iSup_of_le (∅ : Finset I) le_sup_left
  · exact le_iSup_of_le ({i} : Finset I) (le_trans
      (le_iSup (fun j : ↥({i} : Finset I) => obs D (W j.val)) ⟨i,by simp⟩) le_sup_right)

def Raw.toPlane [F.IsComplete P] : PlaneNoise P F k where
  N := D.N
  eval := D.eval
  count := D.count
  measurable := fun S ms fs => D.measurable ⟨S,ms,fs⟩
  version := fun S ms fs => D.version ⟨S,ms,fs⟩
  law := fun S ms fs => D.law ⟨S,ms,fs⟩
  past := fun s S ms fs => D.past s ⟨S,ms,fs⟩
  fresh := D.fresh

section Marked
variable {δ : Stable.Index}

def forgetMark : Point → Plane := Prod.map NNReal.toReal Prod.fst

theorem forgetMark_meas : Measurable forgetMark :=
  measurable_coe_nnreal_real.prodMap measurable_fst

/-- Project the actual selected measure, keeping the given time and space coordinates. -/
theorem mapped_intensity (δ : Stable.Index) (hk : 0 < k) :
    (Limit.select (atomic δ hk) (intensity δ)).map forgetMark =
      ENNReal.ofReal (2*(k:ℝ)^2) • planeArea := by
  have e := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : ((volume : Measure ℝ).comap NNReal.toReal).map NNReal.toReal =
      volume.restrict (Ioi (0:ℝ)) := by
    rw [e.map_comap, NNReal.range_coe]
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rw [atomic_intensity, forgetMark, ← Measure.map_prod_map _ _
    measurable_coe_nnreal_real measurable_fst,ht,Measure.map_fst_prod,
    smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,
    Measure.prod_smul_right,planeArea]

private theorem project_mass (δ : Stable.Index) (hk : 0 < k) (A : Win) :
    Limit.select (atomic δ hk) (intensity δ) (forgetMark ⁻¹' A.val) =
      ENNReal.ofReal (2*(k:ℝ)^2) * planeArea A.val := by
  rw [← Measure.map_apply forgetMark_meas A.property.1, mapped_intensity,
    smul_apply,smul_eq_mul]

private theorem project_fin (δ : Stable.Index) (hk : 0 < k) (A : Win) :
    Limit.select (atomic δ hk) (intensity δ) (forgetMark ⁻¹' A.val) ≠ ∞ := by
  rw [project_mass]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top A.property.2

def markWindow (δ : Stable.Index) (hk : 0 < k) (A : Win) : Window δ :=
  Limit.pullWindow (atomic δ hk) (forgetMark ⁻¹' A.val)
    (forgetMark_meas A.property.1) (project_fin δ hk A)

private theorem mark_mem (δ : Stable.Index) (hk : 0 < k) (A : Win)
    (z : Point) (hz : z ∈ (markWindow δ hk A).carrier) :
    ((z.1:ℝ), z.2.1) ∈ A.val := hz.1

variable (M : MarkedPRM δ P F) (hk : 0 < k)

def markedCount (S : Set Plane) : Ω → ℕ := by
  classical
  exact if hs : MeasurableSet S ∧ planeArea S ≠ ∞ then
    M.count (markWindow δ hk ⟨S,hs⟩) else fun _ => 0

theorem markedCount_eq (A : Win) :
    markedCount M hk A.val = M.count (markWindow δ hk A) := by
  classical
  simp only [markedCount,dite_eq_left A.property]

theorem markedFuture_le (s : ℝ≥0) :
    observations (markedCount M hk) s ≤ futureCounts M.count s := by
  refine iSup_le fun B => ?_
  rw [markedCount_eq]
  have hb (z : Point) (hz : z ∈ (markWindow δ hk B.val).carrier) : s < z.1 :=
    NNReal.coe_lt_coe.mp (B.property _ (mark_mem δ hk B.val z hz))
  exact le_iSup (fun A : {W : Window δ // ∀ p ∈ W.carrier, s < p.1} =>
    MeasurableSpace.comap (M.count A.val) inferInstance) ⟨markWindow δ hk B.val,hb⟩

/-- An actual `MarkedPRM` yields primitive planar counts by the baseline atomic selection. -/
def ofMarked : Raw P F k where
  N := fun ω => (Driven.observed M (atomic δ hk) ω).map forgetMark
  eval := by
    intro S hs
    have ha := forgetMark_meas hs
    have hb := relabel_meas (atomic δ hk) ha
    simp only [Driven.observed, Limit.select, Measure.map_apply forgetMark_meas hs,
      Measure.map_apply (relabel_meas _) ha, Measure.restrict_apply hb]
    exact M.eval _ (hb.inter (markSet_meas _))
  count := markedCount M hk
  measurable := by
    intro A
    rw [markedCount_eq]
    exact M.measurable _
  version := by
    intro A
    simp only [Measure.map_apply forgetMark_meas A.property.1,markedCount_eq]
    exact (Limit.counts M (atomic δ hk) _ (forgetMark_meas A.property.1) (project_fin δ hk A)).1
  law := by
    intro A
    rw [markedCount_eq]
    refine (Limit.counts M (atomic δ hk) _ (forgetMark_meas A.property.1)
      (project_fin δ hk A)).2.trans ?_
    rw [project_mass,ENNReal.toNNReal_mul]
    apply congrArg poissonMeasure
    unfold countRate
    have hx : (ENNReal.ofReal (2*(k:ℝ)^2)).toNNReal = 2*(k:ℝ≥0)^2 := by
      apply NNReal.eq
      rw [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow,NNReal.coe_natCast]
      exact ENNReal.toReal_ofReal (by positivity)
    rw [hx]
  disjoint := by
    intro n A hd
    simp only [markedCount_eq]
    apply M.disjoint
    intro i j hij
    exact disjoint_left.mpr fun z hi hj => disjoint_left.mp (hd hij)
      (mark_mem δ hk (A i) z hi) (mark_mem δ hk (A j) z hj)
  past := by
    intro s A hs
    rw [markedCount_eq]
    exact M.past s _ (fun z hz => NNReal.coe_le_coe.mp (hs _ (mark_mem δ hk A z hz)))
  future := fun s => indep_of_indep_of_le (M.future s) le_rfl (markedFuture_le M hk s)

def markedPlane [F.IsComplete P] : PlaneNoise P F k :=
  (ofMarked M hk).toPlane

theorem marked_fresh [F.IsComplete P] (s : ℝ≥0) (S : Set Plane)
    (ms : MeasurableSet S) (fs : planeArea S ≠ ∞)
    (hs : ∀ z ∈ S, (s:ℝ) < z.1) :
    Indep (countInfo F (markedCount M hk) s S)
      (MeasurableSpace.comap (markedCount M hk S) inferInstance) P :=
  (ofMarked M hk).fresh s S ms fs hs

end Marked

/-- Exact equivalence for the actual E-valued density: equality in H_T and
the representative formulation used by PlaneNoise.MildAt. -/
theorem mildAt_iff_hilbert {γ : ℝ} {v : Paths.Field Ω} (B : PlaneNoise P F k)
    (T : ℕ) (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k)
    (h : Admissible 2 γ) (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω)) :
    B.MildAt T b hk h hp μ ↔
      ∀ᵐ ω ∂P, X T v ω = deterministic T μ hk + B.convolution T b hk h hp ω := by
  constructor
  · intro hs
    filter_upwards [hs,X_ae T hp (path_rep hv)] with ω hw hx
    apply Lp.ext
    filter_upwards [hw,hx,deterministic_ae T μ hk,
      Lp.coeFn_add (deterministic T μ hk) (B.convolution T b hk h hp ω)] with z hz ha hb hc
    rw [ha,hc,Pi.add_apply,hb]
    exact hz
  · intro hs
    filter_upwards [hs,X_ae T hp (path_rep hv)] with ω hw hx
    rw [hw] at hx
    filter_upwards [hx,deterministic_ae T μ hk,
      Lp.coeFn_add (deterministic T μ hk) (B.convolution T b hk h hp ω)] with z ha hb hc
    rw [hc,Pi.add_apply,hb] at ha
    exact ha.symm

section Estimates
variable {γ t : ℝ} {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
  [∀ n, (Fn n).IsRightContinuous]

/-- The same compensated Hilbert convolution as in the existing K2 interface.
No pointwise shot equation or extra approximation data are required. -/
theorem estimates_raw (R : ∀ n, 2 ≤ n → Raw (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      (R n hn).toPlane.MildAt T b (by omega : 0 < n) h (hp n hn) μ)
    (ht : 0 ≤ t) : MarkedEstimates Pn t b γ u :=
  estimates_plane (fun n hn => (R n hn).toPlane) μ b h u hp hs ht

theorem estimates_marked {δ : Stable.Index}
    (B : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      (markedPlane (B n hn) (by omega : 0 < n)).MildAt T b (by omega : 0 < n)
        h (hp n hn) μ)
    (ht : 0 ≤ t) : MarkedEstimates Pn t b γ u :=
  estimates_plane (fun n hn => markedPlane (B n hn) (by omega : 0 < n)) μ b h u hp hs ht


theorem estimates_hilbert (R : ∀ n, 2 ≤ n → Raw (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T → ∀ᵐ ω ∂Pn n,
      X T (u n) ω = deterministic T μ (by omega : 0 < n) +
        (R n hn).toPlane.convolution T b (by omega : 0 < n) h (hp n hn) ω)
    (ht : 0 ≤ t) : MarkedEstimates Pn t b γ u :=
  estimates_raw R μ b h u hp (fun n hn T hT =>
    (mildAt_iff_hilbert (R n hn).toPlane T μ b (by omega : 0 < n)
      h (hp n hn) (hv n hn)).mpr (hs n hn T hT)) ht

end Estimates
end FilteredPlane
end SHEUnified.K2

#check SHEUnified.K2.FilteredPlane.Raw.fresh
#print axioms SHEUnified.K2.FilteredPlane.Raw.fresh
#check SHEUnified.K2.FilteredPlane.Raw.toPlane
#print axioms SHEUnified.K2.FilteredPlane.Raw.toPlane
#check SHEUnified.K2.FilteredPlane.mapped_intensity
#print axioms SHEUnified.K2.FilteredPlane.mapped_intensity
#check SHEUnified.K2.FilteredPlane.ofMarked
#print axioms SHEUnified.K2.FilteredPlane.ofMarked
#check SHEUnified.K2.FilteredPlane.markedPlane
#print axioms SHEUnified.K2.FilteredPlane.markedPlane
#check SHEUnified.K2.FilteredPlane.marked_fresh
#print axioms SHEUnified.K2.FilteredPlane.marked_fresh
#check SHEUnified.K2.FilteredPlane.estimates_raw
#print axioms SHEUnified.K2.FilteredPlane.estimates_raw
#check SHEUnified.K2.FilteredPlane.estimates_marked
#print axioms SHEUnified.K2.FilteredPlane.estimates_marked
#check SHEUnified.K2.FilteredPlane.mildAt_iff_hilbert
#print axioms SHEUnified.K2.FilteredPlane.mildAt_iff_hilbert
#check SHEUnified.K2.FilteredPlane.estimates_hilbert
#print axioms SHEUnified.K2.FilteredPlane.estimates_hilbert
#check SHEUnified.K2.FilteredPlane.Raw.mk
#print SHEUnified.K2.FilteredPlane.Raw
#print SHEUnified.K2.FilteredPlane.observations
#print SHEUnified.K2.FilteredPlane.Raw.toPlane
#print SHEUnified.K2.PlaneNoise.MildAt
