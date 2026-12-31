import L43.Limit

/-! Local data need no expectation bound after release. A common stopped
strip suffices both for gluing and for the vector equation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}


structure Budgets (F : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0)
    (G : Ω → ℝ × ℝ → ℝ) where
  Q : ℕ → Ω → ℝ × ℝ → ℝ
  τ : ℕ → Ω → WithTop ℝ≥0
  stop : ∀ k, IsStoppingTime F (τ k)
  cover : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (T : WithTop ℝ≥0) ≤ τ k ω
  same : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ k ω →
    Q k ω p = G ω p
  sq : ∀ k, ∃ g : ScalarField Ω, PredictableField F g ∧ energy P T 0 g ≠ ∞ ∧
    ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] Q k ω

variable (R : Budgets F P T G) {τ : Ω → WithTop ℝ≥0}

include hc in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem vector_local (B : Integral P F T) (had : ScalarAdapted B)
    (hs : IsStoppingTime F τ) (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (he : ∀ᵐ ω ∂P, ∀ᵐ q ∂box T univ, (q.1 : WithTop ℝ≥0) ≤ τ ω →
      u q.1 ω q.2 = v q.1 ω q.2) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω → ∀ᵐ p ∂Clock.spaceTime T,
      B.vector (drive A T c u) T ω p = B.vector (drive A T c v) T ω p := by
  let σ := boundedStop τ T
  have ht : ∀ᵐ ω ∂P, σ ω ≤ T :=
    ae_of_all _ fun ω => WithTop.coe_le_coe.mp ((bounded_eq τ T ω).le.trans (min_le_right ..))
  have hle (ω : Ω) : liftTime σ ω ≤ τ ω := (bounded_eq τ T ω).le.trans (min_le_left ..)
  have hh := hf.stopped hg (bounded_stop hs T)
  have hz : energy P T 1 (diffAt σ u v) = 0 := by
    unfold LinearInputs16.energy
    rw [← lintegral_zero_fun (μ := P)]
    apply lintegral_congr_ae
    filter_upwards [he] with ω hw
    have he' : slice (diffAt σ u v) ω =ᵐ[Clock.spaceTime T] 0 := by
      rw [Filter.EventuallyEq,← Local20.Cap.map_box,Local20.Cap.embedding.ae_map_iff]
      filter_upwards [hw] with q hq
      change (if ((q.1 : ℝ).toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω then
        (u - v) (q.1 : ℝ).toNNReal ω q.2 else 0) = 0
      rw [Real.toNNReal_coe]
      split
      · rename_i h
        exact sub_eq_zero.mpr (hq (h.trans (hle ω)))
      · rfl
    rw [cost_congr he' 1]
    simp [LinearInputs16.cost]
  have hn := noise_norm B A hc hh (by norm_num : (0:ℝ) < 1) (hz.trans_ne ENNReal.zero_ne_top)
  rw [show normη P T 1 (diffAt σ u v) = 0 by simp [normη,hz], mul_zero,
    nonpos_iff_eq_zero, norm_eq (Past.field_pred B A c _ hc hh had),
    eLpNorm_eq_zero_iff two_ne_zero] at hn
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hr := rational_strip ht (projected B A hc hf hg (bounded_stop hs T))
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hn,Past.field_eq B A c _ hc hh,hr]
    with ω hw h1 h2 hτ
  rw [spaceTime_eq] at hw h1 h2 ⊢
  filter_upwards [hw,h1,h2,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
    with p h3 h4 h5 hp
  have h : p.1.toNNReal ≤ σ ω := by
    apply WithTop.coe_le_coe.mp
    change _ ≤ liftTime (boundedStop τ T) ω
    rw [bounded_eq,min_eq_right hτ]
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hp.2)
  apply sub_eq_zero.mp
  rw [h5 h,← h4]
  exact (mul_eq_zero.mp h3).resolve_left (wp _ _).ne'

include hu hb hm hc in
theorem layers (hA : RestrictsHeat A) (hd : 0 ≤ δ) :
    ∃ X : ℕ → ScalarField Ω, ∀ k, Solves D A T U δ M c (X k) (R.Q k) ∧
      energy P T 0 (X k) ≠ ∞ := by
  have h (k : ℕ) : ∃ x, Solves D A T U δ M c x (R.Q k) ∧ energy P T 0 x ≠ ∞ := by
    obtain ⟨g,hp,hf,hg⟩ := R.sq k
    exact picard D hu hb hm A hc hA hd hp hf hg
  exact Classical.axiomOfChoice h

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem box_bound (T : ℝ≥0) : ∀ᵐ q ∂box T univ, q.1 ≤ T :=
  (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ h => h.1.2

include hu hb hm hc R in
theorem glue (hA : RestrictsHeat A) (hd : 0 ≤ δ) :
    ∃ u : ScalarField Ω, Solves D A T U δ M c u G := by
  obtain ⟨X,hX⟩ := layers D hu hb hm A hc R hA hd
  have hpair (j k : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ q ∂box T univ,
      (q.1 : WithTop ℝ≥0) ≤ min (R.τ j ω) (R.τ k ω) → X j q.1 ω q.2 = X k q.1 ω q.2 := by
    obtain ⟨p,s,e⟩ := (hX j).1
    obtain ⟨p',s',e'⟩ := (hX k).1
    refine stopped_locality D hu hb hm A hc hd ((R.stop j).min (R.stop k)) p p' s s' e e' ?_
    filter_upwards [R.same j,R.same k] with ω h1 h2
    filter_upwards [h1,h2] with p h3 h4 h
    exact (h3 (le_min_iff.mp h).1).trans (h4 (le_min_iff.mp h).2).symm
  let u : ScalarField Ω := fun s ω y => limUnder atTop (fun n => X n s ω y)
  have hp : PredictableField F u := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm (j : ℕ) : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => X j q.1.1 q.1.2 q.2) := (hX j).1.1
    exact (StronglyMeasurable.limUnder (l := atTop) (fun j => (hm j).stronglyMeasurable)).measurable
  have he (k : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ q ∂box T univ, (q.1 : WithTop ℝ≥0) ≤ R.τ k ω →
      u q.1 ω q.2 = X k q.1 ω q.2 := by
    filter_upwards [ae_all_iff.mpr (fun j => hpair j k),R.cover] with ω hw hc'
    filter_upwards [ae_all_iff.mpr hw,box_bound T] with q hq ht h
    have ht' : Tendsto (fun j => X j q.1 ω q.2) atTop (𝓝 (X k q.1 ω q.2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hc'] with j hj
      exact (hq j (le_min ((WithTop.coe_le_coe.mpr ht).trans hj) h)).symm
    exact ht'.limUnder_eq
  have hs : Square P T univ u := by
    filter_upwards [ae_all_iff.mpr he,R.cover,ae_all_iff.mpr (fun j => (hX j).1.2.1)]
      with ω hw hc' hm'
    obtain ⟨k,hk⟩ := hc'.exists
    apply (hm' k).ae_eq
    filter_upwards [hw k,box_bound T] with q hq ht
    exact (hq ((WithTop.coe_le_coe.mpr ht).trans hk)).symm
  have hf : FieldL2 P F T u := ⟨hp,of_square (show Pred F u from hp) hs⟩
  refine ⟨u,hp,hs,prefixes D hu hb hm A hc hA hd hf ?_⟩
  have hstep (k : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ R.τ k ω →
      ∀ᵐ p ∂Clock.spaceTime T, slice u ω p =
        G ω p + (op D hu hb hm hd T).vector (drive A T c u) T ω p := by
    obtain ⟨p,s,e⟩ := (hX k).1
    have hg : FieldL2 P F T (X k) := ⟨p,of_square (show Pred F (X k) from p) s⟩
    have hv := vector_local A hc _ (op_adapted D hu hb hm hd T) (R.stop k) hf hg (he k)
    filter_upwards [at_time D hu hb hm A hc hd hg e,R.same k,he k,hv] with ω h1 h2 h3 h4 hk
    have h5 : slice u ω =ᵐ[Clock.spaceTime T] slice (X k) ω := by
      rw [Filter.EventuallyEq,← Local20.Cap.map_box,Local20.Cap.embedding.ae_map_iff]
      filter_upwards [h3,box_bound T] with q hq ht
      change u (q.1 : ℝ).toNNReal ω q.2 = X k (q.1 : ℝ).toNNReal ω q.2
      rw [Real.toNNReal_coe]
      exact hq ((WithTop.coe_le_coe.mpr ht).trans hk)
    specialize h4 hk
    rw [spaceTime_eq] at h1 h2 h4 h5 ⊢
    filter_upwards [h1,h2,h4,h5,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
      with p h6 h7 h8 h9 ht
    rw [h9,h6,h7 ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans hk),h8]
  filter_upwards [ae_all_iff.mpr hstep,R.cover] with ω hw hc'
  obtain ⟨k,hk⟩ := hc'.exists
  exact hw k hk

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.glue
