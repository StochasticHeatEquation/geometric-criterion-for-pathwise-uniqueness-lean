import CMPhysicalRecord
import Unified.Theory11.Simple

/-! Every nonempty window at positive times has one and only one
leading point almost surely under the original PRM. This derives
existence of a mark from the finite window laws themselves. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

theorem first_exists (hb : ∀ p ∈ B.carrier, 0 < p.1) :
    ∀ᵐ ω ∂P, lead B (D.N ω) ↔ D.N ω B.carrier ≠ 0 := by
  filter_upwards [D.all_atoms_ge_one,D.atomic_support,time_simple D,D.version B]
    with ω h1 h2 h3 h4
  constructor
  · rintro ⟨p,hp⟩ h0
    have he := measure_mono_null (singleton_subset_iff.mpr hp.2.1) h0
    exact one_ne_zero (hp.2.2.2.symm.trans he)
  intro h0
  let S := atoms id (D.N ω) ∩ B.carrier
  have hf : S.Finite := finite_atoms h1 MeasurableEmbedding.id B.carrier (D.count B ω)
    (by simpa using h4)
  have hn : S.Nonempty := by
    by_contra hs
    apply h0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h2] with p hp e
    exact hs ⟨p,hp,e⟩
  obtain ⟨p,hp',hmin'⟩ := hf.toFinset.exists_min_image (fun z => z.1)
    (show hf.toFinset.Nonempty by obtain ⟨q,hq⟩ := hn; exact ⟨q,hf.mem_toFinset.mpr hq⟩)
  have hp := hf.mem_toFinset.mp hp'
  have hmin (q : Point) (hq : q ∈ S) : p.1 ≤ q.1 := hmin' q (hf.mem_toFinset.mpr hq)
  have ht := h3 p.1 (hb p hp.2)
  have hu : D.N ω {p} = 1 := le_antisymm
    ((measure_mono (singleton_subset_iff.mpr (show p ∈ {q : Point | q.1 = p.1} from rfl))).trans ht)
    (h1 p hp.1)
  have hlo : 1 ≤ D.N ω (through B p) :=
    hu.symm.trans_le (measure_mono (singleton_subset_iff.mpr (show p ∈ through B p from ⟨hp.2,le_rfl⟩)))
  have hhi : D.N ω (through B p) ≤ 1 := by
    apply le_trans _ ht
    apply measure_mono_ae
    filter_upwards [h2] with q hq h
    exact le_antisymm h.2 (hmin q ⟨hq,h.1⟩)
  exact ⟨p,by rw [h4];finiteness,hp.2,le_antisymm hhi hlo,hu⟩

theorem first_unique (hb : ∀ p ∈ B.carrier, 0 < p.1) :
    ∀ᵐ ω ∂P, (∃! p, first B p (D.N ω)) ↔ D.count B ω ≠ 0 := by
  filter_upwards [first_exists B D hb,D.version B] with ω h1 h2
  rw [h2,Nat.cast_ne_zero] at h1
  refine ⟨fun h => h1.mp h.exists,fun h => ?_⟩
  obtain ⟨p,hp⟩ := h1.mpr h
  exact ⟨p,hp,fun q hq => first_single B hq hp⟩

theorem first_physical (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) {c : ℝ} (hc : 1 < c) :
    let E := actualBand a s hh x hc
    ∀ᵐ ω ∂P, (∃! p, first E p (D.N ω)) ↔ D.count E ω ≠ 0 := by
  apply first_unique
  intro p hp
  exact (show 0 < s+h/4 by positivity).trans_le hp.1.1

end DotCM.Gate
#check @DotCM.Gate.first_exists
#print axioms DotCM.Gate.first_exists
#check @DotCM.Gate.first_unique
#print axioms DotCM.Gate.first_unique
#check @DotCM.Gate.first_physical
#print axioms DotCM.Gate.first_physical
