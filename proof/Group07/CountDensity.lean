import Group07.VectorBox
import Group07.Scalar
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- The domain contains the predictable rectangles. Only deterministic
indicator membership is required here, with no reference to an integral. -/
def HasBlocks (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℕ)
    (E : Submodule ℝ (Lp (H T) 2 (P.prod (Clock.spaceTime T)))) : Prop :=
  ∀ s : ℝ≥0, ∀ U : Set Ω, MeasurableSet[F s] U → ∀ S : Set Plane, MeasurableSet S →
    planeArea S ≠ ∞ → (∀ p ∈ S, (s:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)) →
    ∀ c : H T, ∃ (ms : MeasurableSet (U ×ˢ S)) (fs : P.prod (Clock.spaceTime T) (U ×ˢ S) ≠ ∞),
      indicatorConstLp 2 ms fs c ∈ E

namespace Blocks

/- The positive-window pi-system proof specializes Unified.PoissonPredictable
to ordinary Lebesgue time and space, with a vector direction held fixed. -/
def rects (F : Filtration ℝ≥0 m) : Set (Set (Ω × Plane)) :=
  {R | ∃ s : ℝ≥0, ∃ U, MeasurableSet[F s] U ∧ ∃ S : Set Plane,
    MeasurableSet S ∧ (∀ p ∈ S, s < p.1.toNNReal) ∧ R = U ×ˢ S}

theorem rects_pi : IsPiSystem (rects F) := by
  rintro _ ⟨s,E,hE,U,hU,hu,rfl⟩ _ ⟨t,G,hG,V,hV,hv,rfl⟩ _
  exact ⟨max s t, E ∩ G,
    (F.mono (le_max_left s t) _ hE).inter (F.mono (le_max_right s t) _ hG),
    U ∩ V, hU.inter hV, fun p hp => max_lt (hu p hp.1) (hv p hp.2), prod_inter_prod⟩

def xy (p : Ω × Plane) := ((p.2.1.toNNReal,p.1),p.2.2)

theorem rect_coords (F : Filtration ℝ≥0 m) (B : Set (Ω × Plane))
    (hb : ∀ p ∈ B, 0 < p.2.1.toNNReal) :
    @Measurable B ((ℝ≥0 × Ω) × ℝ)
      ((MeasurableSpace.generateFrom (rects F)).comap Subtype.val)
      (F.predictable.prod inferInstance) (fun p => xy p.val) := by
  let : MeasurableSpace B := (MeasurableSpace.generateFrom (rects F)).comap Subtype.val
  have basic (S) (hS : S ∈ rects F) : MeasurableSet ((Subtype.val : B → _) ⁻¹' S) :=
    ⟨S, MeasurableSpace.measurableSet_generateFrom hS, rfl⟩
  have ht : Measurable (fun p : Plane => p.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  apply Measurable.prodMk
  · rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro E _
      change MeasurableSet {p : B | (xy p.val).1 ∈ {⊥} ×ˢ E}
      convert MeasurableSet.empty using 1
      ext p
      simp only [xy,mem_ofPred_eq,mem_prod,mem_singleton_iff,bot_eq_zero,
        (hb _ p.property).ne',false_and,notMem_empty]
    · intro s E he
      change MeasurableSet {p : B | (xy p.val).1 ∈ Ioi s ×ˢ E}
      convert basic (E ×ˢ {p : Plane | s < p.1.toNNReal})
        ⟨s,E,he,_,measurableSet_lt measurable_const ht,fun _ h => h,rfl⟩ using 1
      ext p
      simp [xy, and_comm]
  · intro S hS
    convert basic (univ ×ˢ {p : Plane | 0 < p.1.toNNReal ∧ p.2 ∈ S})
      ⟨0,_,MeasurableSet.univ,_,(measurableSet_lt (measurable_const (a := (0:ℝ≥0))) ht).inter
        (measurable_snd hS),fun _ h => h.1,rfl⟩ using 1
    ext p
    have hp := Real.toNNReal_pos.mp (hb _ p.property)
    simp [hp]

theorem rect_predictable (T : ℕ) (b : Scheme 2) (γ : ℝ) (k : ℕ)
    (hp : Paths.PredictableField F.predictable v) :
    Measurable[F.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ =>
      weightedHeat T ((coefficient b γ k p.2 (v p.1.1 p.1.2 p.2)).toReal,p.1.1,p.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1,p.2)) :=
    ((SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst).prodMk measurable_snd
  have hf : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      (coefficient b γ k p.2 (v p.1.1 p.1.2 p.2)).toReal) :=
    clip_meas b γ k measurable_snd hp
  exact (weightedHeat_meas T).comp (hf.prodMk hy)

end Blocks
open Blocks

theorem kernel_in_domain [IsProbabilityMeasure P] (b : Scheme 2)
    (h : Admissible 2 γ) (k : ℕ) (hp : Paths.PredictableField F.predictable v)
    {E : Submodule ℝ (Lp (H T) 2 (P.prod (Clock.spaceTime T)))} (block : HasBlocks P F T E) :
    (scalarKernel_mem (P:=P) T b h k hp).toLp _ ∈ E.topologicalClosure := by
  let A : Set Plane := Ioc (0:ℝ) ((T:ℝ≥0):ℝ) ×ˢ Icc (-(k:ℝ)) k
  let B : Set (Ω × Plane) := univ ×ˢ A
  have ma : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
  have mb : MeasurableSet B := MeasurableSet.univ.prod ma
  have ha : planeArea A ≠ ∞ := by
    unfold planeArea A
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,Real.volume_Icc,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have ha' (p) (hp' : p ∈ B) : 0 < p.2.1.toNNReal := Real.toNNReal_pos.mpr hp'.2.1.1
  have hB : B ∈ rects F :=
    ⟨0,_,MeasurableSet.univ,_,ma,fun _ hx => Real.toNNReal_pos.mpr hx.1.1,rfl⟩
  have hm := scalarKernel_meas T b γ k hp
  have hf := scalarKernel_mem (P:=P) T b h k hp
  have eq : (hf.indicator mb.nullMeasurableSet).toLp _ = hf.toLp _ := by
    apply MemLp.toLp_congr
    have ht : ∀ᵐ p ∂P.prod (Clock.spaceTime T), p.2.1 ∈ Ioc (0:ℝ) ((T:ℝ≥0):ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (strip_ae T)
    filter_upwards [ht] with p ht
    by_cases hy : |p.2.2| ≤ (k:ℝ)
    · rw [indicator_of_mem (show p ∈ B from ⟨mem_univ _,ht,abs_le.mp hy⟩)]
    · simp [indicator,scalarKernel_apply,Conditional.coefficient,hy]
  rw [← eq]
  apply boxed_vector (Submodule.isClosed_topologicalClosure _) mb hm hf
  intro S hS c
  obtain ⟨W,hw,he⟩ := rect_coords F B ha' (rect_predictable T b γ k hp hS)
  have eq' : B ∩ scalarKernel T b γ k v ⁻¹' S = B ∩ W := by
    ext p
    exact and_congr_right fun hx => (Set.ext_iff.mp he (⟨p,hx⟩ : B)).symm
  let V := linePull E.topologicalClosure c
  have hi {U : Set (Ω × Plane)} (hu : U ∈ rects F) (hsub : U ⊆ B) :
      HasIndicator V U := by
    obtain ⟨s,R,hR,L,hL,hl,rfl⟩ := hu
    rcases R.eq_empty_or_nonempty with h0 | ⟨ω,hω⟩
    · rw [h0,empty_prod]
      exact HasIndicator.empty
    have hLA : L ⊆ A := fun p hL' => (hsub (show (ω,p) ∈ R ×ˢ L from ⟨hω,hL'⟩)).2
    have hs (p) (hL' : p ∈ L) : (s:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ) := by
      have ht := NNReal.coe_lt_coe.mpr (hl p hL')
      rw [Real.coe_toNNReal _ (hLA hL').1.1.le] at ht
      exact ⟨ht,(hLA hL').1.2⟩
    obtain ⟨ms,fs,H⟩ := block s R hR L hL (ne_top_of_le_ne_top ha (measure_mono hLA)) hs c
    exact ⟨ms,fs,(linePull_indicator c ms fs).mpr (Submodule.le_topologicalClosure _ H)⟩
  have hmem : HasIndicator V (B ∩ W) := by
    apply hasIndicator_inter_of_generateFrom
      (linePull_closed (Submodule.isClosed_topologicalClosure E) c) rects_pi (hi hB Subset.rfl) _ hw
    intro U hu
    rcases (B ∩ U).eq_empty_or_nonempty with h0|h0
    · rw [h0]; exact HasIndicator.empty
    exact hi (rects_pi _ hB _ hu h0) inter_subset_left
  rw [← eq'] at hmem
  obtain ⟨ms,fs,hc⟩ := hmem
  exact ⟨ms,fs,(linePull_indicator c ms fs).mp hc⟩

end SHEUnified.K2

#check SHEUnified.K2.kernel_in_domain
#print axioms SHEUnified.K2.kernel_in_domain
