import Unified.CoupleMap
import JointFactor06

/- A common probability space for two records of equal law.  Its filtration
tests preimages in BOTH original filtrations, including their null events.
Neither original sample space is assumed to be standard Borel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable

variable {Ω Δ B : Type*} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
  [c : MeasurableSpace B] {P : Measure Ω} {Q : Measure Δ} {R : Measure B}
  {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d} {p : Ω → B} {q : Δ → B}

theorem completeMap [P.IsComplete] (hp : MeasurePreserving p P R) :
    @MeasurePreserving Ω (NullMeasurableSpace B R) m
      (NullMeasurableSpace.instMeasurableSpace (μ:=R)) p P R.completion := by
  have h : @Measurable Ω (NullMeasurableSpace B R) m
      (NullMeasurableSpace.instMeasurableSpace (μ:=R)) p := by
    intro S hS
    exact ((show @NullMeasurableSet B c S R from hS).preimage hp.quasiMeasurePreserving).measurable_of_complete
  refine ⟨h,?_⟩
  ext S hS
  rw [Measure.map_apply h hS]
  exact hp.measure_preimage (show @NullMeasurableSet B c S R from hS)

def common (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) (p : Ω → B) (q : Δ → B) :
    Filtration ℝ≥0 c where
  seq t := c ⊓ ((F t).map p ⊓ (G t).map q)
  mono' := fun _ _ h => inf_le_inf le_rfl (inf_le_inf
    (MeasurableSpace.map_mono (F.mono h)) (MeasurableSpace.map_mono (G.mono h)))
  le' _ := inf_le_left

theorem common_left (t : ℝ≥0) : @Measurable Ω B (F t) (common F G p q t) p :=
  fun _ hs => hs.2.1

theorem common_right (t : ℝ≥0) : @Measurable Δ B (G t) (common F G p q t) q :=
  fun _ hs => hs.2.2

theorem common_meas {E : Type*} [e : MeasurableSpace E] {f : B → E} {t : ℝ≥0}
    (hm : Measurable f) (hl : Measurable[F t] (f ∘ p)) (hr : Measurable[G t] (f ∘ q)) :
    Measurable[common F G p q t] f :=
  fun _ hs => ⟨hm hs,hl hs,hr hs⟩

instance common_rc [F.IsRightContinuous] [G.IsRightContinuous] :
    (common F G p q).IsRightContinuous := by
  constructor
  intro t S hs
  rw [Filtration.rightCont_eq] at hs
  simp only [MeasurableSpace.measurableSet_iInf] at hs
  obtain ⟨r,hr⟩ := exists_gt t
  refine ⟨(hs r hr).1,?_,?_⟩
  · change MeasurableSet[F t] (p ⁻¹' S)
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    exact fun s h => (hs s h).2.1
  · change MeasurableSet[G t] (q ⁻¹' S)
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    exact fun s h => (hs s h).2.2

theorem common_complete [R.IsComplete] [F.IsComplete P] [G.IsComplete Q]
    (hp : MeasurePreserving p P R) (hq : MeasurePreserving q Q R) :
    (common F G p q).IsComplete R := by
  constructor
  intro S hS t
  exact ⟨measurableSet_of_null hS,
    Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P)
      (hp.quasiMeasurePreserving.preimage_null hS) t,
    Filtration.IsComplete.measurableSet_of_null (𝓕:=G) (μ:=Q)
      (hq.quasiMeasurePreserving.preimage_null hS) t⟩

theorem reflect_ae (hp : MeasurePreserving p P R) {A : B → Prop}
    (hm : MeasurableSet {z | A z}) (ha : ∀ᵐ w ∂P, A (p w)) : ∀ᵐ z ∂R, A z := by
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable hm).mpr ha

theorem indep_image (hp : MeasurePreserving p P R) {U V : MeasurableSpace B}
    (hu : U ≤ c) (hv : V ≤ c) (hi : Indep (U.comap p) (V.comap p) P) :
    Indep U V R := by
  letI : MeasurableSpace B := c
  rw [Indep_iff] at hi ⊢
  intro A D ha hd
  rw [← hp.measure_preimage ((hu _ ha).inter (hv _ hd)).nullMeasurableSet,
    ← hp.measure_preimage (hu _ ha).nullMeasurableSet,
    ← hp.measure_preimage (hv _ hd).nullMeasurableSet]
  exact hi _ _ ⟨A,ha,rfl⟩ ⟨D,hd,rfl⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure R] {a : Index}

abbrev WhiteSignal := NoiseSet → ℝ
abbrev MarkSignal (a : Index) := Measure Point × (Window a → ℕ)

def whiteSignal (W : WhiteNoise P F) (w : Ω) : WhiteSignal := fun A => W.value A w

def markSignal (D : MarkedPRM a P F) (w : Ω) : MarkSignal a :=
  (D.N w, fun A => D.count A w)

theorem white_meas (W : WhiteNoise P F) : Measurable (whiteSignal W) :=
  measurable_pi_iff.mpr W.measurable

theorem mark_meas (D : MarkedPRM a P F) : Measurable (markSignal D) :=
  (Measure.measurable_of_measurable_coe D.N D.eval).prodMk (measurable_pi_iff.mpr D.measurable)

variable {H : Filtration ℝ≥0 c}

def imageWhite (W : WhiteNoise P F) (hp : MeasurePreserving p P R)
    (hpast : ∀ t, @Measurable Ω B (F t) (H t) p)
    (Z : B → WhiteSignal) (hm : Measurable Z) (he : ∀ w, Z (p w) = whiteSignal W w)
    (ha : ∀ (t : ℝ≥0) (A : NoiseSet), (∀ u ∈ A.carrier, u.1 ≤ (t:ℝ)) → Measurable[H t] (fun z => Z z A)) :
    WhiteNoise R H where
  value A z := Z z A
  measurable A := (measurable_pi_apply A).comp hm
  gaussian n A b := by
    obtain ⟨v,hv,hl⟩ := W.gaussian n A b
    refine ⟨v,hv,?_⟩
    have hj : Measurable (fun z => ∑ i, b i * Z z (A i)) :=
      Finset.measurable_fun_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply _).comp hm)
    rw [← hp.map_eq, Measure.map_map hj hp.measurable]
    simpa only [Function.comp_def,he,whiteSignal] using hl
  past := ha
  future t := by
    refine indep_image hp (H.le t) ?_ ?_
    · unfold futureNoise
      exact iSup_le fun A => ((measurable_pi_apply A.val).comp hm).comap_le
    refine indep_of_indep_of_le_left ?_ (hpast t).comap_le
    have h : (futureNoise (fun A z => Z z A) t).comap p = futureNoise W.value t := by
      unfold futureNoise
      simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,
        he,whiteSignal]
    rw [h]
    exact W.future t

def imageMark (D : MarkedPRM a P F) (hp : MeasurePreserving p P R)
    (hpast : ∀ t, @Measurable Ω B (F t) (H t) p)
    (Z : B → MarkSignal a) (hm : Measurable Z) (he : ∀ w, Z (p w) = markSignal D w)
    (ha : ∀ (t : ℝ≥0) (A : Window a), (∀ u ∈ A.carrier, u.1 ≤ t) → Measurable[H t] (fun z => (Z z).2 A)) :
    MarkedPRM a R H where
  N z := (Z z).1
  eval S hS := (Measure.measurable_coe hS).comp hm.fst
  count A z := (Z z).2 A
  measurable A := (measurable_pi_apply A).comp hm.snd
  version A := by
    refine reflect_ae hp (measurableSet_eq_fun ((Measure.measurable_coe A.measurable).comp hm.fst)
      ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
        ((measurable_pi_apply A).comp hm.snd))) ?_
    simpa only [he,markSignal] using D.version A
  law A := by
    have h : Measurable (fun z => (Z z).2 A) := (measurable_pi_apply A).comp hm.snd
    rw [← hp.map_eq, Measure.map_map h hp.measurable]
    simpa only [Function.comp_def,he,markSignal] using D.law A
  disjoint n A hd := by
    have h (i : Fin n) : Measurable (fun z => (Z z).2 (A i)) :=
      (measurable_pi_apply (A i)).comp hm.snd
    have hf (i : Fin n) : R.map (fun z => (Z z).2 (A i)) = P.map (D.count (A i)) := by
      rw [← hp.map_eq,Measure.map_map (h i) hp.measurable]
      simp only [Function.comp_def,he,markSignal]
    have hj : Measurable (fun z i => (Z z).2 (A i)) := measurable_pi_iff.mpr h
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h i).aemeasurable)).mpr
    simp only [hf]
    rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable),
      ← hp.map_eq,Measure.map_map hj hp.measurable]
    simp only [Function.comp_def,he,markSignal]
  past := ha
  future t := by
    refine indep_image hp (H.le t) ?_ ?_
    · unfold futureCounts
      exact iSup_le fun A => ((measurable_pi_apply A.val).comp hm.snd).comap_le
    refine indep_of_indep_of_le_left ?_ (hpast t).comap_le
    have h : (futureCounts (a:=a) (fun A z => (Z z).2 A) t).comap p = futureCounts D.count t := by
      unfold futureCounts
      simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,
        he,markSignal]
    rw [h]
    exact D.future t

end Unified.JointTransport

#check @Unified.JointTransport.completeMap
#print axioms Unified.JointTransport.completeMap
#check @Unified.JointTransport.common_left
#print axioms Unified.JointTransport.common_left
#check @Unified.JointTransport.common_right
#print axioms Unified.JointTransport.common_right
#check @Unified.JointTransport.common_meas
#print axioms Unified.JointTransport.common_meas
#check @Unified.JointTransport.common_rc
#print axioms Unified.JointTransport.common_rc
#check @Unified.JointTransport.common_complete
#print axioms Unified.JointTransport.common_complete
#check @Unified.JointTransport.reflect_ae
#print axioms Unified.JointTransport.reflect_ae
#check @Unified.JointTransport.indep_image
#print axioms Unified.JointTransport.indep_image
#check @Unified.JointTransport.white_meas
#print axioms Unified.JointTransport.white_meas
#check @Unified.JointTransport.mark_meas
#print axioms Unified.JointTransport.mark_meas
#check @Unified.JointTransport.imageWhite
#print axioms Unified.JointTransport.imageWhite
#check @Unified.JointTransport.imageMark
#print axioms Unified.JointTransport.imageMark
