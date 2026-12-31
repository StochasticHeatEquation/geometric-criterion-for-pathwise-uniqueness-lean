import SHEUnified.FiniteRecord

open MeasureTheory ProbabilityTheory TopologicalSpace Set Unified.Theory14
open scoped ENNReal
noncomputable section
namespace SHEUnified

variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure (ℝ × M)} {A : Ω → Set (ℝ × M)}

def windowPoints (M : Type) [MeasurableSpace M] [StandardBorelSpace M] (z : WindowCode) :
    Set (ℝ × M) := {p | p ∈ readWindow M z}

open Classical in
def windowCount (B : Set (ℝ × M)) (z : WindowCode) : ℕ :=
  ((readWindow M z).map (fun p => if p ∈ B then 1 else 0)).sum

theorem windowCount_measurable {B : Set (ℝ × M)} (hb : MeasurableSet B) :
    Measurable (windowCount B) := by
  classical
  apply readWindow_measurable (fun w : List (ℝ × M) =>
    (w.map (fun p => if p ∈ B then (1 : ℕ) else 0)).sum)
  intro n
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) hb) measurable_const measurable_const

theorem windowCount_exact (B : Set (ℝ × M)) (z : WindowCode) :
    Measure.count (B ∩ windowPoints M z) = (windowCount B z : ℝ≥0∞) := by
  classical
  let w := readWindow M z
  have nodup : w.Nodup :=
    List.Pairwise.imp (fun h e => (ne_of_lt h) (congrArg Prod.fst e)) (readWindow_ordered M z)
  have h : B ∩ windowPoints M z = ↑(w.toFinset.filter (· ∈ B)) := by
    ext p
    simp [windowPoints,w,and_comm]
  rw [h,Measure.count_apply_finset,windowCount,← List.sum_toFinset _ nodup]
  simp

def windowRecord (I : Dual.Input P μ A) (W : Set (ℝ × M)) (ω : Ω) : WindowCode :=
  fun U => if 0 < I.count (embeddingReal (ℝ × M) ⁻¹' U.val ∩ W) ω then 1 else 0

/-- Record a finite window by counts on countably many measurable cuts.
All identities are simultaneous over this countable family only. -/
theorem windowRecord_exact (I : Dual.Input P μ A) (simple : ∀ᵐ ω ∂P, InjOn Prod.fst (A ω))
    {W : Set (ℝ × M)} (mw : MeasurableSet W) (fw : μ W ≠ ∞) :
    Measurable (windowRecord I W) ∧
      ∀ᵐ ω ∂P, windowPoints M (windowRecord I W ω) = W ∩ A ω := by
  classical
  let cut (U : countableBasis ℝ) := embeddingReal (ℝ × M) ⁻¹' U.val ∩ W
  have mc (U) : MeasurableSet (cut U) :=
    ((measurable_embeddingReal _) (isOpen_of_mem_countableBasis U.property).measurableSet).inter mw
  have fc (U) : μ (cut U) ≠ ∞ := ne_top_of_le_ne_top fw (measure_mono inter_subset_right)
  constructor
  · apply measurable_pi_iff.mpr
    intro U
    exact Measurable.ite (measurableSet_lt measurable_const (I.meas (cut U) (mc U) (fc U)))
      measurable_const measurable_const
  filter_upwards [simple,I.version W mw fw,ae_all_iff.mpr fun U =>
    I.version (cut U) (mc U) (fc U)] with ω hs hn hu
  have fin := Measure.count_apply_lt_top.mp (hn.trans_lt (ENNReal.natCast_lt_top _))
  obtain ⟨w,hw,mem⟩ := sort_timed_points fin.toFinset
    (hs.mono (by rw [fin.coe_toFinset]; exact inter_subset_right))
  have eq (p : ℝ × M) : p ∈ w ↔ p ∈ W ∩ A ω := (mem p).trans fin.mem_toFinset
  have hit : windowRecord I W ω = windowHits w := by
    funext U
    have hc : (cut U ∩ A ω).Nonempty ↔ 0 < I.count (cut U) ω := by
      rw [← Measure.count_ne_zero_iff,hu U,Nat.cast_ne_zero,Nat.pos_iff_ne_zero]
    have hh : 0 < I.count (cut U) ω ↔ ∃ p ∈ w, embeddingReal (ℝ × M) p ∈ U.val := by
      rw [← hc]
      constructor
      · rintro ⟨p,⟨he,hp⟩,ha⟩
        exact ⟨p,(eq p).mpr ⟨hp,ha⟩,he⟩
      · rintro ⟨p,hp,he⟩
        exact ⟨p,⟨he,((eq p).mp hp).1⟩,((eq p).mp hp).2⟩
    change (if 0 < I.count (cut U) ω then 1 else 0 : ℕ) = _
    simp only [hh,windowHits]
  rw [hit,windowPoints,readWindow_hits hw]
  exact Set.ext eq

/-- Counts in the record law are the original Poisson counts in the
intersection with W. Independence is transferred on every finite family
of disjoint measurable sets. -/
theorem window_input [IsProbabilityMeasure P] (I : Dual.Input P μ A)
    (simple : ∀ᵐ ω ∂P, InjOn Prod.fst (A ω)) {W : Set (ℝ × M)}
    (mw : MeasurableSet W) (fw : μ W ≠ ∞) :
    Nonempty (Dual.Input (P.map (windowRecord I W)) (μ.restrict W) (windowPoints M)) := by
  let R := windowRecord I W
  obtain ⟨mr,rep⟩ := windowRecord_exact I simple mw fw
  letI : IsProbabilityMeasure (P.map (windowRecord I W)) :=
    ⟨by rw [Measure.map_apply mr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have fin (B : Set (ℝ × M)) : μ (B ∩ W) ≠ ∞ :=
    ne_top_of_le_ne_top fw (measure_mono inter_subset_right)
  have eq (B : Set (ℝ × M)) (mb : MeasurableSet B) :
      (windowCount B ∘ R) =ᵐ[P] I.count (B ∩ W) := by
    filter_upwards [rep,I.version _ (mb.inter mw) (fin B)] with ω he hc
    apply Nat.cast_injective (R := ℝ≥0∞)
    change (windowCount B (windowRecord I W ω) : ℝ≥0∞) = _
    rw [← windowCount_exact,he,← inter_assoc,hc]
  have push (B : Set (ℝ × M)) (mb : MeasurableSet B) :
      (P.map (windowRecord I W)).map (windowCount B) = P.map (I.count (B ∩ W)) :=
    (Measure.map_map (windowCount_measurable mb) mr).trans (Measure.map_congr (eq B mb))
  refine ⟨⟨windowCount,fun _ mb _ => windowCount_measurable mb,
    fun B _ _ => ae_of_all _ (windowCount_exact B),?_,?_⟩⟩
  · intro B mb _
    rw [push B mb,Measure.restrict_apply mb]
    exact I.law _ (mb.inter mw) (fin B)
  · intro n B mb _ disj
    have h := I.disj n (fun j => B j ∩ W) (fun j => (mb j).inter mw)
      (fun j => fin (B j)) (fun _ _ hij => (disj hij).mono inter_subset_left inter_subset_left)
    have hm : Measurable (fun z j => windowCount (B j) z) :=
      measurable_pi_iff.mpr fun j => windowCount_measurable (mb j)
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun j => (windowCount_measurable (mb j)).aemeasurable)).mpr
    rw [Measure.map_map hm mr]
    have he : (fun ω j => windowCount (B j) (R ω)) =ᵐ[P] (fun ω j => I.count (B j ∩ W) ω) := by
      filter_upwards [ae_all_iff.mpr fun j => eq (B j) (mb j)] with ω hω
      exact funext hω
    refine (Measure.map_congr he).trans ?_
    rw [h.map_fun_eq_pi_map (fun j => (I.meas _ ((mb j).inter mw) (fin (B j))).aemeasurable)]
    exact congrArg Measure.pi (funext fun j => (push (B j) (mb j)).symm)

end SHEUnified
