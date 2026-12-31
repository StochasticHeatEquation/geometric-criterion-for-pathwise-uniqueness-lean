import Unified.Theory14.EventFilter
import SheTheorem.StoppedField

open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {σ τ : Ω → WithTop ℝ≥0}

abbrev Domain (Ω : Type) := (ℝ≥0 × Ω) × ℝ × ℝ

@[instance_reducible]
def predSpace (F : Filtration ℝ≥0 m) := F.predictable.prod (inferInstance : MeasurableSpace (ℝ × ℝ))

def interval (σ τ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {q | (q.1 : WithTop ℝ≥0) ∈ Ioc (σ q.2) (τ q.2)}

theorem interval_pred (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) :
    MeasurableSet[F.predictable] (interval σ τ) := by
  have he : interval σ τ =
      {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2} \
      {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2} := by
    ext ⟨s,ω⟩
    simp only [interval,mem_ofPred_eq,mem_Ioc,mem_sdiff]
    constructor
    · rintro ⟨h,g⟩
      have hp : (↑(0 : ℝ≥0) : WithTop ℝ≥0) < s := lt_of_le_of_lt bot_le h
      exact ⟨⟨WithTop.coe_lt_coe.mp hp,g⟩,fun b => h.not_ge b.2⟩
    · rintro ⟨⟨hp,h⟩,g⟩
      exact ⟨lt_of_not_ge (fun e => g ⟨hp,e⟩),h⟩
  rw [he]
  exact (SheTheorem.predictable_stochasticInterval ht).diff
    (SheTheorem.predictable_stochasticInterval hs)

variable {B : Set (Domain Ω)}

def gate (σ τ : Ω → WithTop ℝ≥0) (B : Set (Domain Ω)) (ω : Ω) : Set Point :=
  {p | (p.1,ω) ∈ interval σ τ ∧ ((p.1,ω),p.2) ∈ B}

theorem gate_pred (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hb : MeasurableSet[predSpace F] B) :
    MeasurableSet[predSpace F] ((interval σ τ ×ˢ univ) ∩ B) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact ((interval_pred hs ht).prod MeasurableSet.univ).inter hb

theorem swap_meas : Measurable[m.prod inferInstance,predSpace F]
    (fun z : Ω × Point => ((z.2.1,z.1),z.2.2)) := by
  have h := (measurable_snd.fst.prodMk measurable_fst :
    Measurable (fun z : Ω × Point => (z.2.1,z.1))).mono le_rfl
      (SheTheorem.predictable_le_ambient F)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact h.prodMk measurable_snd.snd

theorem gate_meas (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hb : MeasurableSet[predSpace F] B) :
    MeasurableSet {z : Ω × Point | z.2 ∈ gate σ τ B z.1} := by
  simpa only [preimage,mem_inter_iff,mem_prod,mem_univ,and_true,gate,mem_ofPred_eq]
    using (swap_meas (F := F) (gate_pred hs ht hb))

def stopped (N : Ω → Measure Point) (A : Set Point) (σ τ : Ω → WithTop ℝ≥0)
    (B : Set (Domain Ω)) (ω : Ω) := select (gate σ τ B ω) (read (N ω) A)

variable {N : Ω → Measure Point} {A : Set Point} {ω : Ω}

theorem stopped_meas (he : ∀ C, MeasurableSet C → Measurable (fun ω => N ω C))
    (ha : MeasurableSet A) (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hb : MeasurableSet[predSpace F] B) :
    Measurable (stopped N A σ τ B) :=
  select_meas (read_meas he ha) (gate_meas hs ht hb)

omit m in
theorem stopped_mem (h : Records (N ω) A (read (N ω) A)) (p : Point) :
    p ∈ stopped N A σ τ B ω ↔ p ∈ A ∧ σ ω < (p.1 : WithTop ℝ≥0) ∧
      (p.1 : WithTop ℝ≥0) ≤ τ ω ∧ ((p.1,ω),p.2) ∈ B ∧ 1 ≤ N ω {p} := by
  rw [stopped,(h.select (gate σ τ B ω)).mem p]
  simp only [gate,interval,mem_inter_iff,mem_ofPred_eq,mem_Ioc]
  tauto

omit m in
theorem stopped_empty (h : τ ω ≤ σ ω) : stopped N A σ τ B ω = [] := by
  classical
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have hg : p ∈ gate σ τ B ω := of_decide_eq_true (List.mem_filter.mp hp).2
  exact hg.1.1.not_ge (hg.1.2.trans h)

theorem Records.empty {μ : Measure Point} {l : List Point} (hl : Records μ A l) :
    l = [] ↔ μ A = 0 := by rw [hl.mass]; simp

/-- One event for all stopping rules, acceptance events and integrands. -/
theorem stopped_ae (D : MarkedPRM a P F) (A : Window a) :
    ∀ᵐ ω ∂P, ∀ (σ τ : Ω → WithTop ℝ≥0) (B : Set (Domain Ω)),
      Records (D.N ω) (A.carrier ∩ gate σ τ B ω) (stopped D.N A.carrier σ τ B ω) := by
  filter_upwards [records_ae D A] with ω h σ τ B using h.1.select _

theorem stopped_count (D : MarkedPRM a P F) (A : Window a)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) (hb : MeasurableSet[predSpace F] B) :
    Measurable (fun ω => (stopped D.N A.carrier σ τ B ω).length) ∧
    ∀ᵐ ω ∂P, D.N ω (A.carrier ∩ gate σ τ B ω) =
      ((stopped D.N A.carrier σ τ B ω).length : ℝ≥0∞) := by
  refine ⟨length_meas.comp (stopped_meas D.eval A.measurable hs ht hb),?_⟩
  filter_upwards [stopped_ae D A] with ω h using (h σ τ B).mass

theorem stopped_sum (D : MarkedPRM a P F) (A : Window a)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) (hb : MeasurableSet[predSpace F] B)
    {g : Domain Ω → ℝ} (hg : Measurable[predSpace F] g) :
    Measurable (fun ω => ((stopped D.N A.carrier σ τ B ω).map
      (fun p => g ((p.1,ω),p.2))).sum) ∧
    ∀ᵐ ω ∂P, ∫ p in A.carrier ∩ gate σ τ B ω, g ((p.1,ω),p.2) ∂D.N ω =
      ((stopped D.N A.carrier σ τ B ω).map (fun p => g ((p.1,ω),p.2))).sum := by
  refine ⟨sum_meas (stopped_meas D.eval A.measurable hs ht hb) (hg.comp swap_meas),?_⟩
  filter_upwards [stopped_ae D A] with ω h using (h σ τ B).integral _

theorem stopped_lsum (D : MarkedPRM a P F) (A : Window a)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) (hb : MeasurableSet[predSpace F] B)
    {g : Domain Ω → ℝ≥0∞} (hg : Measurable[predSpace F] g) :
    Measurable (fun ω => ((stopped D.N A.carrier σ τ B ω).map
      (fun p => g ((p.1,ω),p.2))).sum) ∧
    ∀ᵐ ω ∂P, ∫⁻ p in A.carrier ∩ gate σ τ B ω, g ((p.1,ω),p.2) ∂D.N ω =
      ((stopped D.N A.carrier σ τ B ω).map (fun p => g ((p.1,ω),p.2))).sum := by
  refine ⟨sum_meas (stopped_meas D.eval A.measurable hs ht hb) (hg.comp swap_meas),?_⟩
  filter_upwards [stopped_ae D A] with ω h using (h σ τ B).lintegral _

end Unified.Theory14.Events
