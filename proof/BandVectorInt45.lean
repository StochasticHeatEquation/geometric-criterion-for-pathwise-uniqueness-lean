import L43.Picard
import Unified.Theory10.BandRaw

/-! Pathwise Bochner integrability on the actual finite PRM band.
The compensator of the band is the difference of two full tails.
No integrability in expectation of the solution is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M L : ℝ} {A : Heat} {c u : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
    {H : ℝ≥0 → Ω → ℝ → Space} {X : ℝ≥0 → Ω → Space}

def jumpVector45 (H : ℝ≥0 → Ω → ℝ → Space) (ω : Ω) (p : Point) : Space :=
  p.2.2 • vecTest H ω (p.1,p.2.1)

include hu hb in
omit m in
theorem vector_tail45 (a : Index) (hδ : 0 < δ) (hm : δ ≤ M)
    {ω : Ω} (hs : MemLp (vecTest H ω) 2 (box S U)) :
    IntegrableOn (jumpVector45 H ω) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) (intensity a) ∧
    (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, jumpVector45 H ω p ∂intensity a) =
      vectorDrift a S U δ H ω - vectorDrift a S U M H ω := by
  let B := upperBand a S hu hb hδ
  let C := upperBand a S hu hb (hδ.trans_le hm)
  have sub : C.carrier ⊆ B.carrier := fun _ h => ⟨h.1,h.2.1,hm.trans_lt h.2.2⟩
  have e : Ioc 0 S ×ˢ U ×ˢ Ioc δ M = B.carrier \ C.carrier := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun h => (not_lt.mpr hp.2.2.2) h.2.2⟩
    intro hp
    exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2,le_of_not_gt fun h => hp.2 ⟨hp.1.1,hp.1.2.1,h⟩⟩
  obtain ⟨hi,he⟩ := tail_integral hu hb hδ a S (vecTest H ω) hs
  have he' := (tail_integral hu hb (hδ.trans_le hm) a S (vecTest H ω) hs).2
  rw [e]
  refine ⟨hi.mono_set sdiff_subset,?_⟩
  unfold jumpVector45
  rw [setIntegral_sdiff C.measurable hi sub,he,he']
  rfl

include hu hb in
omit [IsProbabilityMeasure P] in
theorem strip_one45 {g : Ω → ℝ≥0 × ℝ → ℝ} (a : Index) (hδ : 0 < δ) (M : ℝ)
    (hs : testSquare P S U g) :
    LocalOne a P (markPart S U (Ioc δ M) g) := by
  intro t
  filter_upwards [large_local hu hb hδ hs a t] with ω hw
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioc δ M
  · have h : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioi δ := ⟨hp.1,hp.2.1,hp.2.2.1⟩
    simp only [markPart,indicator_of_mem hp,indicator_of_mem h,le_refl]
  simp [markPart,hp]

omit [IsProbabilityMeasure P] in
theorem norm_pred45 (hp : Pred F H) : testPred F (fun ω p => ‖vecTest H ω p‖) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) := hp
  exact h.norm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

include hu hb in
theorem vector_mem45 (hδ : 0 < δ) (M : ℝ) (hp : Pred F H) (hs : Square P S U H) :
    ∀ᵐ ω ∂P, IntegrableOn (jumpVector45 H ω) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) (D.N ω) := by
  have h : testSquare P S U (fun ω p => ‖vecTest H ω p‖) := hs.mono fun _ hw => hw.norm
  have hm := part_pred (T := S) hu (measurableSet_Ioc : MeasurableSet (Ioc δ M)) (norm_pred45 hp)
  have hi := strip_one45 hu hb a hδ M h
  filter_upwards [D.integrable_N hm hi S] with ω hw
  have h' := hw.mono_set (show Ioc 0 S ×ˢ U ×ˢ Ioc δ M ⊆ {p : Point | p.1 ≤ S}
    from fun _ e => e.1.2)
  have hf : Measurable (jumpVector45 H ω) :=
    measurable_snd.snd.smul ((vec_meas hp).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst)))
  refine Integrable.mono' h'.norm hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p e
  simp [jumpVector45,markPart,e,norm_smul]

end Unified.Theory11.BandClosure
