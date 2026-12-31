import Unified.Local20.SingleHeat

/-! Exact second moment for the original compensated integral. The mark
restriction need not be bounded away from zero. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
def region (S : Set ℝ) : Set Point := {z | z.2.2 ∈ S}
theorem region_meas {S : Set ℝ} (hs : MeasurableSet S) : MeasurableSet (region S) :=
  measurable_snd.snd hs

def variance (a : Index) (S : Set ℝ) := ∫⁻ z in S, ‖z‖ₑ ^ 2 ∂marks a

theorem square_real {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
    (h : Integrable (fun x => f x ^ 2) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem variance_mono (a : Index) {S U : Set ℝ} (h : S ⊆ U) :
    variance a S ≤ variance a U := lintegral_mono_set h

theorem variance_fin (a : Index) {M : ℝ} (hm : 0 < M) : variance a (Ioc 0 M) ≠ ∞ := by
  have hz : IntegrableOn (fun z => z ^ 2) (Ioc 0 M) (marks a) :=
    (small_square a (show 0 < M + 1 by positivity)).mono_set
      (fun _ hp => ⟨hp.1,lt_of_le_of_lt hp.2 (lt_add_one _)⟩)
  exact (square_real (f := id) hz).trans_ne ENNReal.ofReal_ne_top

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

omit [F.IsRightContinuous] in
theorem iso {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : Compensated D g I) (ht : ∀ z, z.2.1 ∉ Ioc (0:ℝ≥0) 1 → g z = 0)
    (hi : (∫⁻ z, ‖g z‖ₑ ^ 2 ∂P.prod (intensity a)) ≠ ∞) :
    (∫⁻ ω, ‖I 1 ω‖ₑ ^ 2 ∂P) = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂P.prod (intensity a) := by
  have p := h.predictable
  have hv : MemLp g 2 (P.prod (intensity a)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      p.measurable.aestronglyMeasurable]
    simpa using lt_top_iff_ne_top.mpr hi
  let L : Localization a P F g :=
    ⟨fun n _ => (n : ℝ≥0),fun n => isStoppingTime_const F (n : ℝ≥0),
      fun n => stopped_memLp (isStoppingTime_const F (n : ℝ≥0)) hv,fun t =>
        ae_of_all _ fun _ => (exists_nat_ge t).imp fun _ hn => WithTop.coe_le_coe.mpr hn⟩
  have he : stopped (fun _ : Ω => ((1:ℝ≥0) : WithTop ℝ≥0)) g = g := by
    funext z
    by_cases hz : z ∈ untilSet (fun _ : Ω => ((1:ℝ≥0) : WithTop ℝ≥0))
    · exact indicator_of_mem hz _
    exact (indicator_of_notMem hz g).trans (ht z fun hh => hz ⟨hh.1,WithTop.coe_le_coe.mpr hh.2⟩).symm
  have heq : I 1 =ᵐ[P] D.predictableIntegral p hv := by
    refine (h.isIntegral.localized_eq p L 1).trans ((D.localized_of_square p L hv 1).trans ?_)
    have e := D.process_ae p hv 1
    rw [D.integral_congr _ _ p hv (EventuallyEq.of_eq he)] at e
    exact e
  rw [lintegral_congr_ae (show (fun ω => ‖I 1 ω‖ₑ ^ 2) =ᵐ[P]
    fun ω => ‖D.predictableIntegral p hv ω‖ₑ ^ 2 from
    heq.mono fun _ hw => congrArg (fun y : ℝ => ‖y‖ₑ ^ 2) hw)]
  rw [square_real (Lp.memLp _).integrable_sq,square_real hv.integrable_sq,
    D.predictable_isometry]

def part (S : Set ℝ) (G : ℝ≥0 → Ω → ℝ → ℝ) :=
  markedSlice (fun ω s y => G s ω y) 0 1 (region S)

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem part_time (S : Set ℝ) (G : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω × Point)
    (ht : z.2.1 ∉ Ioc (0:ℝ≥0) 1) : part S G z = 0 :=
  indicator_of_notMem (show z.2 ∉ region S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1 from
    fun h => ht h.2) (fun p : Point => G p.1 z.1 p.2.1 * max p.2.2 0)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem part_factor {G : ℝ≥0 → Ω → ℝ → ℝ} (p : Tail.Pred F G)
    (hs : MeasurableSet S) (hp : S ⊆ Ioi 0) (a : Index)
    (hv : variance a S ≠ ∞) (ω : Ω) :
    (∫⁻ z, ‖part S G (ω,z)‖ₑ ^ 2 ∂intensity a) =
      variance a S * ∫⁻ y, ‖view G ω y‖ₑ ^ 2 ∂slab := by
  let μ := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 1)
  let ν : Measure ℝ := volume
  let ρ := (marks a).restrict S
  let A := Ioc (0:ℝ≥0) 1 ×ˢ (univ : Set ℝ) ×ˢ S
  have hA : MeasurableSet A := measurableSet_Ioc.prod (MeasurableSet.univ.prod hs)
  have e : Cap.box 1 univ = μ.prod ν := by
    rw [Cap.box,← Measure.prod_restrict,Measure.restrict_univ]
  have e' : (intensity a).restrict A = μ.prod (ν.prod ρ) := by
    unfold μ ν ρ A intensity
    rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ]
  let g := fun z : Point => ‖z.2.2‖ₑ ^ 2 * ‖view G ω (xy z)‖ₑ ^ 2
  have he : (fun z => ‖part S G (ω,z)‖ₑ ^ 2) = A.indicator g := by
    funext z
    by_cases hz : z ∈ A
    · have hmem : z ∈ region S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1 := ⟨hz.2.2,hz.1⟩
      rw [indicator_of_mem hz,part,markedSlice,indicator_of_mem hmem,
        max_eq_left (show 0 < z.2.2 from hp hz.2.2).le,mul_comm,eNorm_mul,mul_pow]
      simp only [g,view,Couple.Lip.slice,xy,Real.toNNReal_coe]
    · have hmem : z ∉ region S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1 :=
        fun h => hz ⟨h.2,mem_univ _,h.1⟩
      rw [indicator_of_notMem hz,part,markedSlice,indicator_of_notMem hmem]
      simp
  have hm : Measurable (fun z => ‖view G ω (Cap.embed z)‖ₑ ^ 2) :=
    ((Couple.Lip.slice_meas p ω).comp Cap.embedding.measurable).eNorm.pow_const (2:ℕ)
  rw [he,lintegral_indicator hA,e',← (measurePreserving_prodAssoc μ ν ρ).lintegral_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding g,Cap.unit_slab,← Cap.map_box,
    Cap.embedding.lintegral_map,e]
  change (∫⁻ z : (ℝ≥0 × ℝ) × ℝ, ‖z.2‖ₑ ^ 2 * ‖view G ω (Cap.embed z.1)‖ₑ ^ 2
    ∂(μ.prod ν).prod ρ) = _
  have hh : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ =>
      ‖z.2‖ₑ ^ 2 * ‖view G ω (Cap.embed z.1)‖ₑ ^ 2) :=
    (measurable_snd.eNorm.pow_const (2:ℕ)).mul (hm.comp measurable_fst)
  rw [lintegral_prod _ hh.aemeasurable,← lintegral_const_mul' _ _ hv]
  apply lintegral_congr
  intro z
  exact lintegral_mul_const (μ := ρ) (‖view G ω (Cap.embed z)‖ₑ ^ 2) ((measurable_id (α := ℝ)).eNorm.pow_const (2:ℕ))

end Unified.Local20.Single
