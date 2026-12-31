import Actual.PoissonSource
import Unified.CoupleJump
import Unified.TailInterface
import Unified.MildShiftPRMJoint
import Unified.Ucp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Restricted-intensity stable clock tail. Only the complement of a
deterministic set is sampled afresh. The original noise, integrand,
conditioning sigma field and final version are on the given space. -/
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail SHEClosed.Actual.Tight
open scoped NNReal ENNReal
noncomputable section
namespace Group13.Band

section MeasureSteps
variable {Ω Λ X : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  [MeasurableSpace X] {P : Measure Ω} {Q : Measure Λ}

/-- Keep all of the original measure on S, with no choice of a count version. -/
def splice (S : Set X) (N N' : Measure X) : Measure X :=
  N.restrict S + N'.restrict Sᶜ

theorem splice_on {S : Set X} (hS : MeasurableSet S) (N N' : Measure X) :
    (splice S N N').restrict S = N.restrict S := by
  simp only [splice, Measure.restrict_add, Measure.restrict_restrict hS,
    inter_self, inter_compl_self, Measure.restrict_empty, add_zero]

/-- The same identity works for the finite random sum and for its compensator. -/
theorem integral_on {S W : Set X} (hS : MeasurableSet S) (hW : MeasurableSet W)
    {g : X → ℝ} (hg : ∀ p ∉ S, g p = 0) (N : Measure X) :
    (∫ p in W, g p ∂N) = ∫ p in W, g p ∂N.restrict S := by
  have he : S.indicator g = g := by
    funext p
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp g
    · rw [indicator_of_notMem hp, hg p hp]
  calc
    _ = ∫ p in W, S.indicator g p ∂N := by rw [he]
    _ = _ := by
      rw [integral_indicator hS, Measure.restrict_restrict hS,
        Measure.restrict_restrict hW, inter_comm]

/-- Completion of the raw product, prior to the right-continuous augmentation. -/
abbrev Extension (P : Measure Ω) (Q : Measure Λ) :=
  NullMeasurableSpace (Ω × Λ) (P.prod Q)

abbrev law (P : Measure Ω) (Q : Measure Λ) : Measure (Extension P Q) :=
  (P.prod Q).completion

instance law_prob [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (law P Q) := ⟨measure_univ (μ := P.prod Q)⟩

def raw (P : Measure Ω) (Q : Measure Λ) (z : Extension P Q) : Ω × Λ := z
def orig (P : Measure Ω) (Q : Measure Λ) := Prod.fst ∘ raw P Q

theorem raw_mp (P : Measure Ω) (Q : Measure Λ) :
    MeasurePreserving (raw P Q) (law P Q) (P.prod Q) := by
  have h : Measurable (raw P Q) :=
    (measurable_id.nullMeasurable (μ := P.prod Q)).measurable'
  refine ⟨h, ?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  rfl

theorem orig_mp (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q] :
    MeasurePreserving (orig P Q) (law P Q) P :=
  measurePreserving_fst.comp (raw_mp P Q)

/-- No measurability hypothesis on the sup over times. -/
theorem orig_outer (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (A : Set Ω) : law P Q (orig P Q ⁻¹' A) = P A := by
  change P.prod Q (Prod.fst ⁻¹' A) = P A
  rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]

theorem orig_lintegral (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q]
    {G : Set Ω} (hG : MeasurableSet G) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in orig P Q ⁻¹' G, f (orig P Q z) ∂law P Q) = ∫⁻ x in G, f x ∂P := by
  have hp := orig_mp P Q
  rw [← lintegral_indicator (hp.measurable hG), ← lintegral_indicator hG]
  have e : (orig P Q ⁻¹' G).indicator (fun z => f (orig P Q z)) =
      fun z => G.indicator f (orig P Q z) := by
    funext z
    by_cases hz : orig P Q z ∈ G <;> simp [hz]
  rw [e]
  exact hp.lintegral_comp (hf.indicator hG)

theorem sections [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {w : Extension P Q → Prop} (h : ∀ᵐ z ∂law P Q, w z) :
    ∀ᵐ y ∂Q, ∀ᵐ x ∂P, w (x,y) := by
  have h' : ∀ᵐ z ∂P.prod Q, w z := h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h')

end MeasureSteps

/-- The two terms are compared at the same window and clipping level.
The band restriction is applied to both the point measure and its intensity. -/
theorem clipped_splice {X : Type*} [MeasurableSpace X] {S W : Set X}
    (hS : MeasurableSet S) (hW : MeasurableSet W)
    (N B ν : Measure X) (n : ℕ) {g : X → ℝ} (hg : ∀ p ∉ S, g p = 0) :
    ((∫ p in W, clipMark n (g p) ∂splice S N B) - ∫ p in W, clipMark n (g p) ∂ν) =
    ((∫ p in W, clipMark n (g p) ∂N.restrict S) - ∫ p in W, clipMark n (g p) ∂ν.restrict S) := by
  have hf : ∀ p ∉ S, clipMark n (g p) = 0 := by
    intro p hp
    rw [hg p hp, clipMark, min_eq_right (Nat.cast_nonneg _),
      max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))]
  rw [integral_on hS hW hf (splice S N B), splice_on hS,
    integral_on hS hW hf ν]

section Rectangles
variable {Ω Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem past_future_prod {A C : MeasurableSpace Ω} {B D : MeasurableSpace Λ}
    (ha : A ≤ m) (hb : B ≤ l) (hc : C ≤ m) (hd : D ≤ l)
    (hx : Indep A C P) (hy : Indep B D Q) :
    Indep (A.prod B) (C.prod D) (@Measure.prod Ω Λ m l P Q) := by
  refine IndepSets.indep (MeasurableSpace.prod_mono ha hb)
    (MeasurableSpace.prod_mono hc hd) (@isPiSystem_prod Ω Λ A B)
    (@isPiSystem_prod Ω Λ C D) (@generateFrom_prod Ω Λ A B).symm
    (@generateFrom_prod Ω Λ C D).symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s,hs,t,ht,rfl⟩ ⟨u,hu,v,hv,rfl⟩
  have rect := @Measure.prod_prod Ω Λ m l P Q inferInstance
  rw [prod_inter_prod, rect, rect, rect,
    (Indep_iff _ _ _).mp hx s u hs hu, (Indep_iff _ _ _).mp hy t v ht hv]
  ac_rfl

def paired (F : Filtration ℝ≥0 m) (J : Filtration ℝ≥0 l) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Λ)) where
  seq t := (F t).prod (J t)
  mono' _ _ h := MeasurableSpace.prod_mono (F.mono h) (J.mono h)
  le' t := MeasurableSpace.prod_mono (F.le t) (J.le t)

end Rectangles

/-- The driving measure is only specified on S. Counts are indexed by the
ambient finite windows, not by any full-intensity random measure. -/
structure Restricted (a : Index) (S : Set Point) {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) where
  band : MeasurableSet S
  N : Ω → Measure Point
  eval : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B)
  count : Window a → Ω → ℕ
  measurable : ∀ A, Measurable (count A)
  version : ∀ A, ∀ᵐ ω ∂P, N ω (A.carrier ∩ S) = (count A ω : ℝ≥0∞)
  poisson : ∀ A, P.map (count A) = poissonMeasure (intensity a (A.carrier ∩ S)).toNNReal
  disjoint : ∀ (n : ℕ) (A : Fin n → Window a),
    Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier) →
    iIndepFun (fun i => count (A i)) P
  past : ∀ t A, (∀ p ∈ A.carrier, p.1 ≤ t) → Measurable[F t] (count A)
  future : ∀ t, Indep (F t) (futureCounts count t) P

namespace Restricted
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {a : Index}
    {S : Set Point} (R : Restricted a S P F)

/-- This also specializes to the original full driver, with S = univ.
For a PRM given only on the band use Restricted directly. -/
def ofDriver (D : MarkedPRM a P F) (hS : MeasurableSet S) : Restricted a S P F where
  band := hS
  N := D.N
  eval := D.eval
  count A := D.count (A.take S hS)
  measurable A := D.measurable _
  version A := D.version (A.take S hS)
  poisson A := D.law (A.take S hS)
  disjoint n A hd := D.disjoint n (fun i => (A i).take S hS)
    (fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left)
  past t A ht := D.past t (A.take S hS) (fun p hp => ht p hp.1)
  future t := by
    refine indep_of_indep_of_le (D.future t) le_rfl (iSup_le fun A => ?_)
    exact le_iSup (fun B : Unified.Shift.after a t =>
      MeasurableSpace.comap (D.count B.val) inferInstance)
      ⟨A.val.take S hS, fun p hp => A.property p hp.1⟩

def counts (A : Window a) (z : Ω × Cloud) : ℕ :=
  R.count A z.1 + tally (A.take Sᶜ R.band.compl) z.2

theorem counts_meas (A : Window a) : Measurable (R.counts A) :=
  ((R.measurable A).comp measurable_fst).add
    ((tally_meas (A.take Sᶜ R.band.compl)).comp measurable_snd)

theorem counts_past (t : ℝ≥0) (A : Window a) (h : ∀ p ∈ A.carrier, p.1 ≤ t) :
    Measurable[paired F (history a) t] (R.counts A) := by
  have l : Measurable[paired F (history a) t, F t] (Prod.fst : Ω × Cloud → Ω) :=
    Measurable.of_comap_le le_sup_left
  have r : Measurable[paired F (history a) t, history a t] (Prod.snd : Ω × Cloud → Cloud) :=
    Measurable.of_comap_le le_sup_right
  exact ((R.past t A h).comp l).add (((uncompletedSource a).past t
    (A.take Sᶜ R.band.compl) (fun p hp => h p hp.1)).comp r)

theorem counts_future (t : ℝ≥0) :
    Indep (paired F (history a) t) (futureCounts R.counts t) (P.prod (cloudLaw a)) := by
  let D := uncompletedSource a
  let L := (futureCounts R.count t).prod (futureCounts D.count t)
  have hx : futureCounts R.count t ≤ m := iSup_le fun A => (R.measurable A.val).comap_le
  have h := past_future_prod (F.le t) ((history a).le t) hx (future_le D t)
    (R.future t) (D.future t)
  refine indep_of_indep_of_le h le_rfl (iSup_le fun A => ?_)
  let B := A.val.take Sᶜ R.band.compl
  have hp : ∀ p ∈ B.carrier, t < p.1 := fun p hp => A.property p hp.1
  have hl : Measurable[futureCounts R.count t] (R.count A.val) :=
    Measurable.of_comap_le (le_iSup (fun B : Unified.Shift.after a t =>
      MeasurableSpace.comap (R.count B.val) inferInstance) A)
  have hr : Measurable[futureCounts D.count t] (D.count B) :=
    Measurable.of_comap_le (le_iSup (fun C : Unified.Shift.after a t =>
      MeasurableSpace.comap (D.count C.val) inferInstance) ⟨B,hp⟩)
  have h1 : Measurable[L, futureCounts R.count t] (Prod.fst : Ω × Cloud → Ω) :=
    Measurable.of_comap_le le_sup_left
  have h2 : Measurable[L, futureCounts D.count t] (Prod.snd : Ω × Cloud → Cloud) :=
    Measurable.of_comap_le le_sup_right
  exact ((hl.comp h1).add (hr.comp h2)).comap_le

/-- A vector on the retained windows and the independent complement has
the same distribution as the two disjoint subvectors of a single cloud. -/
theorem counts_joint {n : ℕ} (A : Fin n → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    (P.prod (cloudLaw a)).map (fun z i => R.counts (A i) z) =
      (cloudLaw a).map (fun y i => tally (A i) y) := by
  let L := fun i => (A i).take S R.band
  let B := fun i => (A i).take Sᶜ R.band.compl
  let X := fun ω i => R.count (A i) ω
  let Y := fun y i => tally (L i) y
  let Z := fun y i => tally (B i) y
  have hx : Measurable X := measurable_pi_iff.mpr fun i => R.measurable (A i)
  have hy : Measurable Y := measurable_pi_iff.mpr fun i => tally_meas (L i)
  have hz : Measurable Z := measurable_pi_iff.mpr fun i => tally_meas (B i)
  have hL : Pairwise (fun i j => Disjoint (L i).carrier (L j).carrier) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  have sourceL : iIndepFun (fun i => tally (L i)) (cloudLaw a) :=
    (uncompletedSource a).disjoint n L hL
  have same : P.map X = (cloudLaw a).map Y := by
    unfold X Y
    rw [(R.disjoint n A hd).map_fun_eq_pi_map (fun i => (R.measurable (A i)).aemeasurable),
      sourceL.map_fun_eq_pi_map
        (fun i => (tally_meas (L i)).aemeasurable)]
    congr 1
    funext i
    exact (R.poisson (A i)).trans ((uncompletedSource a).law (L i)).symm
  have sep : IndepFun Y Z (cloudLaw a) := by
    have h : ∀ i j, Disjoint (L i).carrier (B j).carrier :=
      fun _ _ => disjoint_left.mpr fun _ hp hq => hq.2 hp.2
    have y : Measurable[tallySigma L] Y := (@measurable_pi_iff Cloud (Fin n) (fun _ => ℕ) (tallySigma L) _ Y).mpr (tally_at L)
    have z : Measurable[tallySigma B] Z := (@measurable_pi_iff Cloud (Fin n) (fun _ => ℕ) (tallySigma B) _ Z).mpr (tally_at B)
    exact indep_of_indep_of_le (tally_separate L B h) y.comap_le z.comap_le
  have hj : (P.prod (cloudLaw a)).map (Prod.map X Z) =
      (cloudLaw a).map (fun y => (Y y, Z y)) := by
    rw [← Measure.map_prod_map _ _ hx hz, same,
      sep.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable]
  let add : (Fin n → ℕ) × (Fin n → ℕ) → (Fin n → ℕ) := fun p i => p.1 i + p.2 i
  have hm : Measurable add := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  change (P.prod (cloudLaw a)).map (add ∘ Prod.map X Z) = _
  rw [← Measure.map_map hm (hx.prodMap hz), hj, Measure.map_map hm (hy.prodMk hz)]
  apply Measure.map_congr
  let D := uncompletedSource a
  filter_upwards [ae_all_iff.mpr fun i => D.version (A i),
    ae_all_iff.mpr fun i => D.version (L i), ae_all_iff.mpr fun i => D.version (B i)]
    with y h0 h1 h2
  funext i
  have hdis : Disjoint (L i).carrier (B i).carrier :=
    disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have he : (A i).carrier = (L i).carrier ∪ (B i).carrier := by
    change _ = ((A i).carrier ∩ S) ∪ ((A i).carrier ∩ Sᶜ)
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  have hh := h0 i
  rw [he, measure_union hdis (B i).measurable, h1 i, h2 i, ← Nat.cast_add] at hh
  exact Nat.cast_injective (R := ℝ≥0∞) hh

theorem counts_law (A : Window a) :
    (P.prod (cloudLaw a)).map (R.counts A) = poissonMeasure (intensity a A.carrier).toNNReal := by
  let e := fun f : Fin 1 → ℕ => f 0
  have hj := R.counts_joint (fun _ : Fin 1 => A)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  have he : Measurable e := measurable_pi_apply 0
  have u : Measurable (fun z (_ : Fin 1) => R.counts A z) :=
    measurable_pi_iff.mpr fun _ => R.counts_meas A
  have v : Measurable (fun y (_ : Fin 1) => tally A y) :=
    measurable_pi_iff.mpr fun _ => tally_meas A
  change (P.prod (cloudLaw a)).map (e ∘ (fun z (_ : Fin 1) => R.counts A z)) = _
  rw [← Measure.map_map he u, hj, Measure.map_map he v]
  exact (uncompletedSource a).law A

theorem counts_disjoint (n : ℕ) (A : Fin n → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => R.counts (A i)) (P.prod (cloudLaw a)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (R.counts_meas (A i)).aemeasurable)).mpr
  have sourceA : iIndepFun (fun i => tally (A i)) (cloudLaw a) :=
    (uncompletedSource a).disjoint n A hd
  rw [R.counts_joint A hd,
    sourceA.map_fun_eq_pi_map
      (fun i => (tally_meas (A i)).aemeasurable)]
  congr 1
  funext i
  exact ((uncompletedSource a).law (A i)).trans (R.counts_law (A i)).symm

def combined : MarkedPRM a (P.prod (cloudLaw a)) (paired F (history a)) where
  N z := splice S (R.N z.1) (rain z.2)
  eval B hb := by
    simp only [splice, Measure.add_apply, Measure.restrict_apply hb]
    exact ((R.eval _ (hb.inter R.band)).comp measurable_fst).add
      ((rain_meas _ (hb.inter R.band.compl)).comp measurable_snd)
  count := R.counts
  measurable := R.counts_meas
  version A := by
    have h1 : MeasurePreserving (Prod.fst : Ω × Cloud → Ω) (P.prod (cloudLaw a)) P :=
      measurePreserving_fst
    have h2 : MeasurePreserving (Prod.snd : Ω × Cloud → Cloud)
        (P.prod (cloudLaw a)) (cloudLaw a) := measurePreserving_snd
    filter_upwards [h1.quasiMeasurePreserving.ae (R.version A),
      h2.quasiMeasurePreserving.ae (tally_version (A.take Sᶜ R.band.compl))] with z hx hy
    rw [splice, Measure.add_apply, Measure.restrict_apply A.measurable,
      Measure.restrict_apply A.measurable, counts, Nat.cast_add, hx]
    exact congrArg (fun v : ℝ≥0∞ => (R.count A z.1 : ℝ≥0∞) + v) hy
  law := R.counts_law
  disjoint := R.counts_disjoint
  past := R.counts_past
  future := R.counts_future

end Restricted

section Usual
variable {Ω Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {J : Filtration ℝ≥0 l}

def recordedPair (P : Measure Ω) (Q : Measure Λ)
    (F : Filtration ℝ≥0 m) (J : Filtration ℝ≥0 l) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Extension P Q)) where
  seq t := ((paired F J) t).comap (raw P Q)
  mono' _ _ h := MeasurableSpace.comap_mono ((paired F J).mono h)
  le' t := (MeasurableSpace.comap_mono ((paired F J).le t)).trans (raw_mp P Q).measurable.comap_le

abbrev lifted (P : Measure Ω) (Q : Measure Λ)
    (F : Filtration ℝ≥0 m) (J : Filtration ℝ≥0 l) :=
  usual (law P Q) (recordedPair P Q F J)

theorem orig_past (P : Measure Ω) (Q : Measure Λ)
    (F : Filtration ℝ≥0 m) (J : Filtration ℝ≥0 l) (t : ℝ≥0) :
    Measurable[lifted P Q F J t, F t] (orig P Q) := by
  have h : Measurable[paired F J t, F t] (Prod.fst : Ω × Λ → Ω) :=
    Measurable.of_comap_le le_sup_left
  have k : Measurable[recordedPair P Q F J t, paired F J t] (raw P Q) :=
    Measurable.of_comap_le le_rfl
  exact (h.comp k).mono (le_usual (P := law P Q) (recordedPair P Q F J) t) le_rfl

theorem descend_past [F.IsComplete P] [F.IsRightContinuous]
    {t : ℝ≥0} {A : Set Ω} {V : Set (Extension P Q)}
    (hv : MeasurableSet[lifted P Q F J t] V)
    (he : orig P Q ⁻¹' A =ᵐ[law P Q] V) : MeasurableSet[F t] A := by
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro s hs
  change MeasurableSet[(completed (law P Q) (recordedPair P Q F J)).rightCont t] V at hv
  rw [Filtration.rightCont_eq] at hv
  simp only [MeasurableSpace.measurableSet_iInf] at hv
  obtain ⟨W,hw,hw'⟩ := hv s hs
  change MeasurableSet[(paired F J s).comap (raw P Q)] W at hw
  obtain ⟨U,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hw
  obtain ⟨y,hy⟩ := (sections (P := P) (Q := Q) (he.trans hw')).exists
  have hsec : Measurable[F s, paired F J s] (fun x => (x,y)) :=
    (@measurable_prodMk_right Ω Λ (F s) (J s) y)
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hsec hu) hy

end Usual

namespace Restricted
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {a : Index}
    {S : Set Point} (R : Restricted a S P F)

theorem before_right (t : ℝ≥0) :
    Indep (recordedPair P (cloudLaw a) F (history a) t)
      ((futureCounts R.counts t).comap (raw P (cloudLaw a))) (law P (cloudLaw a)) := by
  rw [Indep_iff]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨u,hu,rfl⟩
  exact (Indep_iff _ _ _).mp (R.counts_future t) s u hs hu

def full : MarkedPRM a (law P (cloudLaw a)) (lifted P (cloudLaw a) F (history a)) :=
  pull_driver R.combined (raw_mp P (cloudLaw a))
    (le_usual (P := law P (cloudLaw a)) (recordedPair P (cloudLaw a) F (history a)))
    (right_future R.combined (raw_mp P (cloudLaw a))
      (J := recordedPair P (cloudLaw a) F (history a)) R.before_right)

theorem full_on (z : Extension P (cloudLaw a)) :
    (R.full.N z).restrict S = (R.N (orig P (cloudLaw a) z)).restrict S :=
  splice_on R.band (R.N (orig P (cloudLaw a) z)) (rain (raw P (cloudLaw a) z).2)

end Restricted

namespace Restricted
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {S : Set Point} (R : Restricted a S P F)
    {r T : ℝ≥0}

/-- The defining primitives use only the restricted measure and its own
restricted compensator. Both terms are clipped on the same finite window
as in Unified.Stable.primitive. -/
def approx (g : Ω × Point → ℝ) (n : ℕ) (t : ℝ≥0) (x : Ω) : ℝ :=
  let W := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  (∫ p in W, clipMark n (g (x,p)) ∂(R.N x).restrict S) -
    ∫ p in W, clipMark n (g (x,p)) ∂(intensity a).restrict S

def Integral (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {x | ∃ t ≤ U, ε < |R.approx g n t x - I t x|})
      atTop (𝓝 0)

theorem primitive_eq {g : Ω × Point → ℝ} (hg : ∀ x p, p ∉ S → g (x,p) = 0)
    (z : Extension P (cloudLaw a)) (n : ℕ) (t : ℝ≥0) :
    primitive a (R.full.N z) (fun p => g (orig P (cloudLaw a) z,p)) n t =
      R.approx g n t (orig P (cloudLaw a) z) := by
  let W := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  have hw : MeasurableSet W :=
    (exhaustion a n).measurable.inter (measurableSet_le measurable_fst measurable_const)
  exact clipped_splice R.band hw (R.N (orig P (cloudLaw a) z))
    (rain (raw P (cloudLaw a) z).2) (intensity a) n (g := fun p => g (orig P (cloudLaw a) z,p))
    (hg (orig P (cloudLaw a) z))

/-- Completion and projection preserve the actual outer probabilities. -/
theorem integral_iff {g : Ω × Point → ℝ} (hg : ∀ x p, p ∉ S → g (x,p) = 0)
    (I : ℝ≥0 → Ω → ℝ) :
    R.Integral g I ↔ Stable.IsIntegral R.full
      (fun z p => g (orig P (cloudLaw a) z,p)) (fun t z => I t (orig P (cloudLaw a) z)) := by
  unfold Integral Stable.IsIntegral
  simp_rw [R.primitive_eq hg]
  have he (U : ℝ≥0) (ε : ℝ) (n : ℕ) :
      law P (cloudLaw a) {z | ∃ t ≤ U,
        ε < |R.approx g n t (orig P (cloudLaw a) z) - I t (orig P (cloudLaw a) z)|} =
        P {x | ∃ t ≤ U, ε < |R.approx g n t x - I t x|} :=
    orig_outer P (cloudLaw a) {x | ∃ t ≤ U, ε < |R.approx g n t x - I t x|}
  simp_rw [he]

theorem supported (S : Set Point) (H : Ω → ℝ≥0 → ℝ → ℝ) (r T : ℝ≥0) (x : Ω)
    (p : Point) (hp : p ∉ S) : markedSlice H r T S (x,p) = 0 :=
  indicator_of_notMem (fun h : p ∈ S ∩ Prod.fst ⁻¹' Ioc r T => hp h.1) _

theorem compensated_iff {H : Ω → ℝ≥0 → ℝ → ℝ}
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2))
    (hf : ∀ᵐ x ∂P, amplitudeClock a H r T x < ∞)
    (I : ℝ≥0 → Ω → ℝ) :
    R.Integral (markedSlice H r T S) I ↔
      Compensated R.full (markedSlice (fun z => H (orig P (cloudLaw a) z)) r T S)
        (fun t z => I t (orig P (cloudLaw a) z)) := by
  have hp := orig_mp P (cloudLaw a)
  have hpred := Couple.marked_pred_lift (orig_past P (cloudLaw a) F (history a))
    (markedSlice_pred h R.band r T)
  have hcost := Couple.local_cost_lift hp (localCost_slice h S hf)
  rw [R.integral_iff (supported S H r T)]
  exact ⟨fun hi => Stable.IsIntegral.compensated
    (g := fun z => markedSlice H r T S (orig P (cloudLaw a) z.1,z.2)) hi hpred hcost,
    fun hi => hi.isIntegral⟩

end Restricted

/-- On a full outer-measure event the coordinate limit is constant on
fibres of the projection. Use a separate subsequence for each integer
horizon. No uncountable intersection of pointwise events is taken. -/
theorem fibre_limit {X Z : Type*} [MeasurableSpace Z] {μ : Measure Z} (π : Z → X)
    (V : ℕ → ℝ≥0 → X → ℝ) (I : ℝ≥0 → Z → ℝ)
    (h : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {z | ∃ t ≤ U, ε < |V n t (π z) - I t z|}) atTop (𝓝 0)) :
    ∃ A : Set Z, (∀ᵐ z ∂μ, z ∈ A) ∧
      ∀ z ∈ A, ∀ w ∈ A, π z = π w → ∀ t, I t z = I t w := by
  choose seq _ hs using fun k : ℕ =>
    ucp_subsequence (P := μ) (T := k) (f := fun n t z => V n t (π z)) (g := I) (h k)
  let A := {z | ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k:ℝ≥0),
    |V (seq k n) t (π z) - I t z| ≤ (1/2:ℝ)^n}
  refine ⟨A, ae_all_iff.mpr hs, ?_⟩
  intro z hz w hw he t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have lim (u : Z) (hu : u ∈ A) :
      Tendsto (fun n => V (seq k n) t (π u)) atTop (𝓝 (I t u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [hu k] with n hn
    rw [Real.dist_eq]
    exact hn t hk.le
  have ez := lim z hz
  rw [he] at ez
  exact tendsto_nhds_unique ez (lim w hw)

namespace Restricted
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {S : Set Point}
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (R : Restricted a S P F) (b : HilbertBasis ι ℝ E)
    {H : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0} {M : ℝ≥0 → Ω → E}

/-- The restricted analogue of Unified.Tail.Jump, defined entirely
on the original space by the canonical compensated primitives. -/
def IsJump (H : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0) (M : ℝ≥0 → Ω → E) : Prop :=
  Adapted F M ∧ (∀ x, IsCadlag (fun t => M t x)) ∧
    ∀ i, R.Integral (markedSlice (fun x s y => component b H i s x y) r T S)
      (fun t x => ⟪b i, M t x⟫_ℝ)

theorem pull_pred (P : Measure Ω) (a : Index) (h : Pred F H) :
    Pred (lifted P (cloudLaw a) F (history a))
      (fun t z => H t (orig P (cloudLaw a) z)) :=
  Measurable.comp h (Couple.pred_prod_lift (E := ℝ)
    (orig_past P (cloudLaw a) F (history a)))

variable [Countable ι]
variable {R b}

theorem IsJump.lift (j : R.IsJump b H r T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    Jump b R.full (fun t z => H t (orig P (cloudLaw a) z)) r T S
      (fun t z => M t (orig P (cloudLaw a) z)) := by
  refine ⟨fun t => (j.1 t).comp (orig_past P (cloudLaw a) F (history a) t),
    fun z => j.2.1 _, fun i => ?_⟩
  have hi : ∀ᵐ x ∂P,
      amplitudeClock a (fun x s y => component b H i s x y) r T x < ∞ := by
    filter_upwards [hf] with x hx
    rw [amplitudeClock_eq]
    exact (clock_mono (zero_lt_one.trans a.property.1).le (component_le b i) r T x).trans_lt
      (lt_top_iff_ne_top.mpr hx)
  exact (R.compensated_iff (H := fun x s y => component b H i s x y)
    (component_pred b h i) hi (fun t x => ⟪b i,M t x⟫_ℝ)).mp (j.2.2 i)

theorem IsJump.zero (j : R.IsJump b H r T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    ∀ᵐ x ∂P, ∀ s ≤ r, M s x = 0 := by
  obtain ⟨_,h0⟩ := (sections (P := P) (Q := cloudLaw a) (j.lift h hf).zero).exists
  exact h0

theorem IsJump.unique {M' : ℝ≥0 → Ω → E} (j : R.IsJump b H r T M)
    (k : R.IsJump b H r T M') (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    ∀ᵐ x ∂P, ∀ t, M t x = M' t x := by
  obtain ⟨_,he⟩ := (sections (P := P) (Q := cloudLaw a) ((j.lift h hf).unique (k.lift h hf))).exists
  exact he

variable (R b)

/-- Disintegrate no stochastic kernel: the approximants depend only on
the first coordinate. All auxiliaries are eliminated from the conclusion. -/
theorem jump_exists [F.IsComplete P] [F.IsRightContinuous] (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    ∃ M, R.IsJump b H r T M := by
  let π := orig P (cloudLaw a)
  let Q := law P (cloudLaw a)
  have hclock : ∀ᵐ z ∂Q, clock a.val r T (fun t z => H t (π z)) z ≠ ∞ :=
    (orig_mp P (cloudLaw a)).quasiMeasurePreserving.ae hf
  obtain ⟨L,j⟩ := Tail.jump_exists b R.full (pull_pred P a h) R.band hclock
  let g := fun i => markedSlice (fun x s y => component b H i s x y) r T S
  have hlim (i : ι) : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Q {z | ∃ t ≤ U,
        ε < |R.approx (g i) n t (π z) - ⟪b i,L t z⟫_ℝ|}) atTop (𝓝 0) := by
    have hi : Stable.IsIntegral R.full (fun z p => g i (π z,p))
        (fun t z => ⟪b i,L t z⟫_ℝ) := (j.2.2 i).isIntegral
    intro U ε hε
    have hc := hi U ε hε
    have e (z : Extension P (cloudLaw a)) (n : ℕ) (t : ℝ≥0) :
        primitive a (R.full.N z) (fun p => g i (π z,p)) n t = R.approx (g i) n t (π z) :=
      R.primitive_eq (supported S (fun x s y => component b H i s x y) r T) z n t
    simp_rw [e] at hc
    exact hc
  choose A ha he using fun i => fibre_limit π (R.approx (g i))
    (fun t z => ⟪b i,L t z⟫_ℝ) (hlim i)
  have good : ∀ᵐ z ∂Q, ∀ i, z ∈ A i := ae_all_iff.mpr ha
  obtain ⟨y,hy⟩ := (sections (P := P) (Q := cloudLaw a) good).exists
  let M := fun t x => L t (x,y)
  have eq : ∀ᵐ z ∂Q, ∀ t, L t z = M t (π z) := by
    filter_upwards [good,(orig_mp P (cloudLaw a)).quasiMeasurePreserving.ae hy] with z hz hw t
    apply b.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact he i z (hz i) (π z,y) (hw i) rfl t
  refine ⟨M, ?_, fun x => j.2.1 (x,y), ?_⟩
  · intro t U hU
    apply descend_past (J := history a) (P := P) (Q := cloudLaw a) (j.1 t hU)
    filter_upwards [eq] with z hz
    exact iff_of_eq (congrArg (fun e => e ∈ U) (hz t).symm)
  · intro i
    apply (R.integral_iff (supported S (fun x s y => component b H i s x y) r T)
      (fun t x => ⟪b i,M t x⟫_ℝ)).mpr
    exact (j.2.2 i).isIntegral.congr_path (eq.mono fun _ he t =>
      congrArg (fun e => ⟪b i,e⟫_ℝ) (he t))

variable {R b}

theorem IsJump.event_tail (j : R.IsJump b H r T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞)
    {G : Set Ω} (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {x | ENNReal.ofReal l < maximum r T M x}) ≤ finiteConstant a *
      ∫⁻ x in G, min 1 (clock a.val r T H x / ENNReal.ofReal (l^a.val)) ∂P := by
  let f := fun x => min 1 (clock a.val r T H x / ENNReal.ofReal (l^a.val))
  have hm : Measurable f := measurable_const.min ((h.clock a.val r T).div_const _)
  have e := (j.lift h hf).stable_clock_tail (pull_pred P a h) R.band
    (orig_past P (cloudLaw a) F (history a) r hG) hl
  rw [← orig_outer P (cloudLaw a)
    (G ∩ {x | ENNReal.ofReal l < maximum r T M x})]
  exact e.trans_eq (congrArg (fun c => finiteConstant a * c)
    (orig_lintegral P (cloudLaw a) (F.le r _ hG) hm))

end Restricted

end Group13.Band

#print axioms Group13.Band.clipped_splice
#print axioms Group13.Band.fibre_limit
#print axioms Group13.Band.Restricted.ofDriver
#print axioms Group13.Band.Restricted.counts_joint
#print axioms Group13.Band.Restricted.combined
#print axioms Group13.Band.Restricted.full
#print axioms Group13.Band.Restricted.full_on
#print axioms Group13.Band.Restricted.primitive_eq
#print axioms Group13.Band.Restricted.integral_iff
#print axioms Group13.Band.Restricted.compensated_iff
#print axioms Group13.Band.Restricted.IsJump.lift
#print axioms Group13.Band.Restricted.IsJump.zero
#print axioms Group13.Band.Restricted.IsJump.unique
#print axioms Group13.Band.Restricted.jump_exists
#print axioms Group13.Band.Restricted.IsJump.event_tail
