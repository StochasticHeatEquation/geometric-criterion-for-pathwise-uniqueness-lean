import DotBias6.WActual
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6


variable {Ω E : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {K : ℝ≥0 → Ω → ℝ → E} {r v : ℝ≥0} {α : ℝ} {Q : Measure Ω} {B : ℝ≥0∞}

def stripMeasure (r v : ℝ≥0) :=
  (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc r v)).prod (volume : Measure ℝ)

instance stripFinite (r v : ℝ≥0) : SFinite (stripMeasure r v) := by
  unfold stripMeasure
  infer_instance

theorem strip_null (r v t : ℝ≥0) : stripMeasure r v {p | p.1 = t} = 0 := by
  have he : {p : ℝ≥0 × ℝ | p.1 = t} = ({t} : Set ℝ≥0) ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [he,stripMeasure,Measure.prod_prod]
  have hm := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe];exact measurableSet_Ici)
  rw [Measure.restrict_apply (measurableSet_singleton _),hm.comap_apply]
  have hs : NNReal.toReal '' ({t} ∩ Ioc r v) ⊆ {(t:ℝ)} :=
    image_subset_iff.mpr fun p hp => congrArg NNReal.toReal (show p = t from hp.1)
  rw [measure_mono_null hs (measure_singleton _),zero_mul]

theorem strip_clock (h : Tail.Pred F K) (α : ℝ) (r v : ℝ≥0) (ω : Ω) :
    Tail.clock α r v K ω = ∫⁻ p, ‖K p.1 ω p.2‖ₑ ^ α ∂stripMeasure r v := by
  have hK : Measurable (fun p : ℝ≥0 × ℝ => K p.1 ω p.2) :=
    (Measurable.mono h (MeasurableSpace.prod_mono
      (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [stripMeasure,lintegral_prod _ (hK.eNorm.pow_const α).aemeasurable]
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (r:ℝ) (v:ℝ) = Ioc r v := by ext s; simp
  let f := fun s : ℝ => ∫⁻ y, ‖K s.toNNReal ω y‖ₑ ^ α
  have hc : (∫⁻ s in Ioc (r:ℝ) (v:ℝ), f s) =
      ∫⁻ s in Ioc r v, f (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
    rw [← he.lintegral_map f, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (r:ℝ) (v:ℝ) ⊆ Ici 0 from
        fun _ hx => r.val_nonneg.trans hx.1.le)]
  simpa only [Tail.clock,f,Real.toNNReal_coe] using hc

def tailCap (r v : ℝ≥0) (α : ℝ) (K : ℝ≥0 → Ω → ℝ → E)
    (B : ℝ≥0∞) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if fieldClock (stripMeasure r v) (fun ω p => ‖K p.1 ω p.2‖ₑ ^ α) t ω ≤ B+1 then K t ω y else 0

theorem tailCap_spec (h : Tail.Pred F K) (ha : 0 < α)
    (hb : ∀ᵐ ω ∂Q, Tail.clock α r v K ω ≤ B) :
    Tail.Pred F (tailCap r v α K B) ∧ (∀ ω, Tail.clock α r v (tailCap r v α K B) ω ≤ B+1) ∧
    ∀ᵐ ω ∂Q, (∀ s y, tailCap r v α K B s ω y = K s ω y) ∧
      Tail.clock α r v (tailCap r v α K B) ω ≤ B := by
  let W := fun (ω : Ω) (p : ℝ≥0 × ℝ) => ‖K p.1 ω p.2‖ₑ ^ α
  let G := {p : ℝ≥0 × Ω | fieldClock (stripMeasure r v) W p.1 p.2 ≤ B+1}
  have hw : Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => W p.1.2 (p.1.1,p.2)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (Measurable.eNorm h).pow_const _
  have hc := hb
  simp_rw [strip_clock h] at hc
  obtain ⟨hm,he,hq⟩ := predictable_field_cap (W := W) hw (strip_null r v) B hc
  have hp : Tail.Pred F (tailCap r v α K B) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.ite (measurable_fst hm) h measurable_const
  refine ⟨hp,fun ω => ?_,?_⟩
  · have hs := he ω
    have hg : MeasurableSet {p : ℝ≥0 × ℝ | (p.1,ω) ∈ G} :=
      (measurable_fst.prodMk measurable_const) (SheTheorem.predictable_le_ambient F G hm)
    rw [← lintegral_indicator hg] at hs
    rw [strip_clock hp]
    refine le_trans (lintegral_mono ?_) hs
    intro p
    change ‖tailCap r v α K B _ _ _‖ₑ ^ α ≤ _
    by_cases hx : (p.1,ω) ∈ G
    · change fieldClock (stripMeasure r v) W p.1 ω ≤ B+1 at hx
      rw [indicator_of_mem (show p ∈ {q : ℝ≥0 × ℝ | (q.1,ω) ∈ G} from hx),tailCap,ite_eq_left hx]
    · change ¬ fieldClock (stripMeasure r v) W p.1 ω ≤ B+1 at hx
      rw [indicator_of_notMem (show p ∉ {q : ℝ≥0 × ℝ | (q.1,ω) ∈ G} from hx),tailCap,ite_eq_right hx]
      simp [ENNReal.zero_rpow_of_pos ha]
  · filter_upwards [hq,hb] with ω hω hω'
    have he (s y) : tailCap r v α K B s ω y = K s ω y := ite_eq_left (hω s)
    exact ⟨he,by simpa only [Tail.clock,he] using hω'⟩

#print axioms strip_null
#print axioms tailCap_spec
end DotBias6
