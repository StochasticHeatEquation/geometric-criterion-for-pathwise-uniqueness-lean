import Unified.DotTakeover.G04NoExplosionR3
import Unified.DotTakeover.G19EAtoms
import Mathlib.Probability.Kernel.MeasurableLIntegral

open MeasureTheory Set Filter ProbabilityTheory Unified Unified.Stable
open SHEUnified.Group19.B50
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Gate
open Recovery Progress SourceR2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {j : Index} (D : MarkedPRM j P F)
    {U : Set (Ω × Point)} {t : ℝ≥0}

theorem past_meas (A : Window j) (ht : ∀ p ∈ A.carrier, p.1 ≤ t) :
    Measurable[F t] (fun ω => (D.N ω).restrict A.carrier) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  let W : Window j := ⟨S ∩ A.carrier,hS.inter A.measurable,
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)⟩
  have hm : Measurable[F t] (fun ω => (D.count W ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (D.past t W (fun p hp => ht _ hp.2))
  intro C hC
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hC)
  filter_upwards [D.version W] with ω e
  simp only [mem_preimage,Measure.restrict_apply hS]
  rw [show D.N ω (S ∩ A.carrier) = _ from e]

theorem section_past (A : Window j) (ht : ∀ p ∈ A.carrier, p.1 ≤ t)
    (hu : Shift.predSet F U) :
    Measurable[F t] (fun ω => D.N ω ((Prod.mk ω ⁻¹' U) ∩ A.carrier)) := by
  classical
  have hm := past_meas D A ht
  let K (ω : Ω) := if D.N ω A.carrier < ∞ then (D.N ω).restrict A.carrier else 0
  have hk : Measurable[F t] K := by
    apply Measurable.ite _ hm measurable_const
    have hh : Measurable[F t] (fun ω => D.N ω A.carrier) := by
      simpa only [Function.comp_def,Measure.restrict_apply_univ] using
        (Measure.measurable_coe MeasurableSet.univ).comp hm
    exact measurableSet_lt hh measurable_const
  have hf (ω : Ω) : IsFiniteMeasure (K ω) := by
    unfold K
    split_ifs with h
    · exact isFiniteMeasure_restrict.mpr h.ne
    infer_instance
  let C := {z : Ω × Point | (z.1,min z.2.1 t,z.2.2) ∈ U}
  have hC : MeasurableSet[(F t).prod inferInstance] C := by
    let : MeasurableSpace Ω := F t
    let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
    have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
    have h := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    exact (h.prodMk measurable_snd.snd) hu
  have hp : Measurable[F t] (fun ω => K ω (Prod.mk ω ⁻¹' C)) :=
    Kernel.measurable_kernel_prodMk_left_of_finite (κ := @Kernel.mk Ω Point (F t) _ K hk) hC hf
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hp hS)
  filter_upwards [D.version A] with ω e
  have ha : D.N ω A.carrier < ∞ := by rw [e]; exact ENNReal.natCast_lt_top _
  have hC' : MeasurableSet (Prod.mk ω ⁻¹' C) :=
    @measurable_prodMk_left Ω Point (F t) _ ω _ hC
  have eq : (Prod.mk ω ⁻¹' C) ∩ A.carrier = (Prod.mk ω ⁻¹' U) ∩ A.carrier := by
    ext p
    simp only [mem_inter_iff,mem_preimage,C,mem_ofPred_eq]
    exact and_congr_left fun h => by rw [min_eq_left (ht p h)]
  simp only [mem_preimage,K,ite_eq_left ha,Measure.restrict_apply hC',eq]

def active (D : MarkedPRM j P F) (U : Set (Ω × Point)) (ω : Ω) (p : Point) :=
  (ω,p) ∈ U ∧ D.N ω {p} ≠ 0

def seen (D : MarkedPRM j P F) (U : Set (Ω × Point)) (t : ℝ≥0) : Set Ω :=
  {ω | ∃ p, active D U ω p ∧ p.1 ≤ t}

theorem seen_past (hu : Shift.predSet F U) (t : ℝ≥0) : MeasurableSet[F t] (seen D U t) := by
  let A (n : ℕ) : Window j := ⟨{p : Point | p.1 ≤ t} ∩ (exhaustion j n).carrier,
    (measurableSet_le measurable_fst measurable_const).inter (exhaustion j n).measurable,
    ne_top_of_le_ne_top (exhaustion j n).finite (measure_mono inter_subset_right)⟩
  let X (n : ℕ) := {ω | 0 < D.N ω ((Prod.mk ω ⁻¹' U) ∩ (A n).carrier)}
  have hm : MeasurableSet[F t] (⋃ n, X n) :=
    MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
      (section_past D (A n) (t:=t) (fun _ h => h.1) hu)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  filter_upwards [D.atomic_support] with ω ha
  constructor
  · rintro ⟨p,⟨hp,hn⟩,ht⟩
    obtain ⟨n,he⟩ := (atom_enters j p).exists
    exact mem_iUnion.mpr ⟨n, lt_of_lt_of_le (pos_iff_ne_zero.mpr hn)
      (measure_mono (singleton_subset_iff.mpr
        (show p ∈ (Prod.mk ω ⁻¹' U) ∩ (A n).carrier from ⟨hp,ht,he⟩)))⟩
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    by_contra h
    have he : (Prod.mk ω ⁻¹' U) ∩ (A n).carrier ⊆ {p | ¬ D.N ω {p} ≠ 0} :=
      fun p hp hne => h ⟨p,⟨hp.1,hne⟩,hp.2.1⟩
    exact hn.ne' (measure_mono_null he (ae_iff.mp ha))

def earliest (D : MarkedPRM j P F) (U : Set (Ω × Point)) (ω : Ω) (p : Point) :=
  active D U ω p ∧ ∀ q, active D U ω q → p.1 ≤ q.1

open Classical in
def pick (D : MarkedPRM j P F) (U : Set (Ω × Point)) (ω : Ω) : Option Point :=
  if h : ∃ p, earliest D U ω p then some h.choose else none

def next (D : MarkedPRM j P F) (U : Set (Ω × Point)) (ω : Ω) : WithTop ℝ≥0 :=
  (pick D U ω).map Prod.fst

omit [F.IsComplete P] in
theorem pick_some {ω : Ω} {p : Point} (e : pick D U ω = some p) : earliest D U ω p := by
  unfold pick at e
  split_ifs at e with h
  · exact (Option.some.inj e) ▸ h.choose_spec

omit [F.IsComplete P] in
theorem pick_none {ω : Ω} (hr : RainOK j (D.N ω))
    (hf : D.N ω (Prod.mk ω ⁻¹' U) ≠ ∞) (e : pick D U ω = none) :
    ∀ p, ¬active D U ω p := by
  intro p hp
  obtain ⟨S,hS⟩ := hr.enumerate hf
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image S Prod.fst ⟨p,(hS p).mpr hp⟩
  have he : ∃ p, earliest D U ω p :=
    ⟨q,(hS q).mp hq,fun a ha => hmin a ((hS a).mpr ha)⟩
  simp [pick,he] at e

theorem next_stop (hu : Shift.predSet F U)
    (hf : ∀ᵐ ω ∂P, D.N ω (Prod.mk ω ⁻¹' U) ≠ ∞) : IsStoppingTime F (next D U) := by
  intro t
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (seen_past D hu t)
  filter_upwards [rain_ok D,hf] with ω hr hfin
  change next D U ω ≤ (t:WithTop ℝ≥0) ↔ ∃ p, active D U ω p ∧ p.1 ≤ t
  unfold next
  cases e : pick D U ω with
  | none =>
    exact iff_of_false (WithTop.coe_lt_top t).not_ge fun ⟨p,hp,_⟩ => pick_none D hr hfin e p hp
  | some p =>
    have hp := pick_some D e
    exact ⟨fun h => ⟨p,hp.1,WithTop.coe_le_coe.mp h⟩,
      fun ⟨q,hq,ht⟩ => WithTop.coe_le_coe.mpr ((hp.2 q hq).trans ht)⟩

variable {E : Type*} [MeasurableSpace E]

def read (D : MarkedPRM j P F) (U : Set (Ω × Point)) (g : Domain Ω → E)
    (d : E) (ω : Ω) : E :=
  match pick D U ω with
  | none => d
  | some p => g (view (ω,p))

/-- The selected point has the original predictable read at the first time.
For the hit event, test the marked set stopped again at its own first time. -/
theorem read_past (hu : Shift.predSet F U) (hpos : ∀ z ∈ U, 0 < z.2.1)
    (hf : ∀ᵐ ω ∂P, D.N ω (Prod.mk ω ⁻¹' U) ≠ ∞)
    {g : Domain Ω → E} (hg : Measurable[F.predictable.prod inferInstance] g)
    (d : E) {A : Set E} (ha : MeasurableSet A) (t : ℝ≥0) :
    MeasurableSet[F t] ((read D U g d ⁻¹' A) ∩ {ω | next D U ω ≤ t}) := by
  let W : Set (Ω × Point) := {z | z ∈ U ∧
    (0 < z.2.1 ∧ (z.2.1:WithTop ℝ≥0) ≤ next D U z.1) ∧ g (view z) ∈ A}
  have hw : Shift.predSet F W := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact MeasurableSet.inter hu ((measurable_fst
      (SheTheorem.predictable_stochasticInterval (next_stop D hu hf))).inter (hg ha))
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (seen_past D hw t)
  filter_upwards [rain_ok D,hf] with ω hr hfin
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,read,next]
  cases e : pick D U ω with
  | none =>
    refine iff_of_false (fun h => (WithTop.coe_lt_top t).not_ge h.2) ?_
    rintro ⟨q,⟨hq,hne⟩,_⟩
    exact pick_none D hr hfin e q ⟨hq.1,hne⟩
  | some p =>
    have hp := pick_some D e
    constructor
    · rintro ⟨h,hp'⟩
      have he : (p.1 : WithTop ℝ≥0) ≤ next D U ω := by rw [next,e]; exact le_rfl
      exact ⟨p,⟨⟨hp.1.1,⟨hpos _ hp.1.1,he⟩,h⟩,hp.1.2⟩,WithTop.coe_le_coe.mp hp'⟩
    · rintro ⟨q,⟨⟨hq,⟨_,ht⟩,hgq⟩,hn⟩,ht'⟩
      have hqp : q.1 ≤ p.1 := by
        change (q.1 : WithTop ℝ≥0) ≤ next D U ω at ht
        rw [next,e] at ht
        exact WithTop.coe_le_coe.mp ht
      have eq := hr.separate q p hn hp.1.2 (le_antisymm hqp (hp.2 q ⟨hq,hn⟩))
      subst q
      exact ⟨hgq,WithTop.coe_le_coe.mpr ht'⟩

theorem read_meas (hu : Shift.predSet F U) (hpos : ∀ z ∈ U, 0 < z.2.1)
    (hf : ∀ᵐ ω ∂P, D.N ω (Prod.mk ω ⁻¹' U) ≠ ∞)
    {g : Domain Ω → E} (hg : Measurable[F.predictable.prod inferInstance] g)
    (d : E) (T : ℝ≥0) (hT : ∀ z ∈ U, z.2.1 ≤ T) :
    Measurable[(next_stop D hu hf).measurableSpace] (read D U g d) := by
  intro A ha
  have h := read_past D hu hpos hf hg d ha
  refine ⟨?_,h⟩
  have he : read D U g d ⁻¹' A =
      ((read D U g d ⁻¹' A) ∩ {ω | next D U ω ≤ T}) ∪
      ({ω | next D U ω ≤ T}ᶜ ∩ { _ω : Ω | d ∈ A}) := by
    ext ω
    by_cases hp : next D U ω ≤ T
    · simp; tauto
    have hne : pick D U ω = none := by
      cases e : pick D U ω with
      | none => rfl
      | some p =>
        apply False.elim
        apply hp
        rw [next,e]
        exact WithTop.coe_le_coe.mpr (hT _ (pick_some D e).1.1)
    simp [read,hne]; tauto
  rw [he]
  exact (le_iSup (fun t => F t) T) _ ((h T).union (((next_stop D hu hf) T).compl.inter (MeasurableSet.const _)))

end G04.Dual.Gate
