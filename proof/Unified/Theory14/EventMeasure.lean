import Unified.Theory14.EventList
import Unified.Theory14.SiteSupport

open MeasureTheory ProbabilityTheory Set TopologicalSpace Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {μ : Measure Point} {A : Set Point} {l : List Point}

/-- The list gives unit atoms in the window and carries the entire restricted measure. -/
structure Records (μ : Measure Point) (A : Set Point) (l : List Point) : Prop where
  ordered : Ordered l
  mem : ∀ p, p ∈ l ↔ p ∈ A ∧ 1 ≤ μ {p}
  unit : ∀ p ∈ l, μ {p} = 1
  support : ∀ᵐ p ∂μ, p ∈ A → 1 ≤ μ {p}

open Classical in
def read (μ : Measure Point) (A : Set Point) :=
  decode (fun U => if μ (U.val ∩ A) ≠ 0 then 1 else 0)

theorem read_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure Point}
    (he : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B)) (ha : MeasurableSet A) :
    Measurable (fun ω => read (N ω) A) := by
  classical
  apply decode_meas.comp
  apply measurable_pi_iff.mpr
  intro U
  exact Measurable.ite (measurableSet_eq_fun
    (he _ ((isOpen_of_mem_countableBasis U.property).measurableSet.inter ha))
    measurable_const).compl measurable_const measurable_const

theorem Records.read_eq (h : Records μ A l) : read μ A = l := by
  classical
  have hh (U : Tests) : μ (U.val ∩ A) ≠ 0 ↔ ∃ p ∈ l, p ∈ U.val := by
    constructor
    · intro hn
      by_contra bad
      apply hn
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h.support] with p hp hm
      exact bad ⟨p,(h.mem p).mpr ⟨hm.2,hp hm.2⟩,hm.1⟩
    · rintro ⟨p,hp,hu⟩ hz
      have h0 := measure_mono_null (singleton_subset_iff.mpr
        (show p ∈ U.val ∩ A from ⟨hu,((h.mem p).mp hp).1⟩)) hz
      rw [h.unit p hp] at h0
      exact one_ne_zero h0
  exact (congrArg decode (show (fun U : Tests => if μ (U.val ∩ A) ≠ 0 then 1 else 0) =
    hit l by funext U; simp [hit,hh])).trans (decode_hit h.ordered)

theorem records_of_window (ma : MeasurableSet A) {n : ℕ} (hc : μ A = n)
    (ha : ∀ᵐ p ∂μ, p ∈ A → 1 ≤ μ {p}) (hu : ∀ p, μ {p} ≤ 1)
    (hi : InjOn Prod.fst {p : Point | 1 ≤ μ {p}}) : Records μ A (read μ A) := by
  classical
  have hf := (Dual.count_support ma hc ha hu).1
  obtain ⟨l,hl,hm⟩ := sorted_exists hf.toFinset
    (hi.mono (fun _ hp => (hf.mem_toFinset.mp hp).2))
  have h : Records μ A l :=
    ⟨hl,fun p => (hm p).trans hf.mem_toFinset,
      fun p hp => le_antisymm (hu p) (hf.mem_toFinset.mp ((hm p).mp hp)).2,ha⟩
  rwa [h.read_eq]

theorem Records.ae_eq (h : Records μ A l) : A =ᵐ[μ] (↑l.toFinset : Set Point) := by
  filter_upwards [h.support] with p hp
  simp only [Finset.mem_coe,List.mem_toFinset,h.mem]
  exact ⟨fun ha => ⟨ha,hp ha⟩,And.left⟩

theorem Records.mass (h : Records μ A l) : μ A = l.length := by
  rw [measure_congr h.ae_eq,← sum_measure_singleton]
  calc
    _ = ∑ _p ∈ l.toFinset, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun p hp => h.unit _ (List.mem_toFinset.mp hp)
    _ = _ := by simp [List.toFinset_card_of_nodup h.ordered.nodup]

theorem Records.lintegral (h : Records μ A l) (g : Point → ℝ≥0∞) :
    ∫⁻ p in A, g p ∂μ = (l.map g).sum := by
  rw [Measure.restrict_congr_set h.ae_eq,lintegral_finset,← List.sum_toFinset g h.ordered.nodup]
  exact Finset.sum_congr rfl fun p hp => by rw [h.unit _ (List.mem_toFinset.mp hp),mul_one]

theorem Records.integral (h : Records μ A l)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Point → E) :
    ∫ p in A, g p ∂μ = (l.map g).sum := by
  have hg : IntegrableOn g (↑l.toFinset : Set Point) μ := by
    rw [← (↑l.toFinset : Set Point).biUnion_of_singleton,integrableOn_finite_biUnion
      l.toFinset.finite_toSet]
    exact fun p hp => integrableOn_singleton (hx := by
      rw [h.unit _ (List.mem_toFinset.mp hp)]; exact ENNReal.one_lt_top)
  rw [Measure.restrict_congr_set h.ae_eq,setIntegral_finset _ hg,
    ← List.sum_toFinset g h.ordered.nodup]
  exact Finset.sum_congr rfl fun p hp => by
    simp [measureReal_def,h.unit _ (List.mem_toFinset.mp hp)]

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index}

/-- No additional simplicity assumption. Zero-time points are excluded by null intensity. -/
theorem records_ae (D : MarkedPRM a P F) (A : Window a) :
    ∀ᵐ ω ∂P, Records (D.N ω) A.carrier (read (D.N ω) A.carrier) ∧
      (read (D.N ω) A.carrier).length = D.count A ω := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [Time16.time_simple D,time_inj D MeasurableEmbedding.id,D.all_atoms_ge_one,
    D.atomic_support,D.version A,hz] with ω ht hi hu ha hc h0
  have h : Records (D.N ω) A.carrier (read (D.N ω) A.carrier) := by
    refine records_of_window A.measurable hc ?_ ?_ ?_
    · filter_upwards [ha] with p hp _
      exact hu p hp
    · intro p
      by_cases hp : p.1 = 0
      · exact le_trans (measure_mono (singleton_subset_iff.mpr hp)) (h0 ▸ zero_le_one)
      exact (measure_mono (singleton_subset_iff.mpr rfl)).trans (ht _ (pos_of_ne_zero hp))
    · intro p hp q hq he
      exact hi (zero_lt_one.trans_le hp).ne' (zero_lt_one.trans_le hq).ne'
        (congrArg NNReal.toReal he)
  exact ⟨h,by exact_mod_cast h.mass.symm.trans hc⟩

end Unified.Theory14.Events
