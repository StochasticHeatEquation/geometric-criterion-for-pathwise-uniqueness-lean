import Unified.RenewJump
import Unified.TimeRestart
import Unified.Theory11.CapMap

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

open Unified.Shift
variable {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}
  (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

/-- Read a future predictable integrand on the original clock, strictly after the cut. -/
def back (τ : Ω → ℝ≥0) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  if τ z.1 < z.2.1 then g (z.1,z.2.1 - τ z.1,z.2.2) else 0

omit m in
lemma shift_back (τ : Ω → ℝ≥0) (h0 : ∀ z, z.2.1 = 0 → g z = 0) :
    shifted τ (back τ g) = g := by
  funext z
  rcases eq_or_ne z.2.1 0 with h|h
  · simp [shifted,translate,back,h,h0 z h]
  · simp [shifted,translate,back,pos_of_ne_zero h]

lemma after_event (b : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[filtration hτ b] B) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | τ p.2 + b < p.1 ∧ p.2 ∈ B} := by
  let q := denseSeq ℝ≥0
  have he : {p : ℝ≥0 × Ω | τ p.2 + b < p.1 ∧ p.2 ∈ B} =
      ⋃ n : ℕ, Ioi (q n) ×ˢ (B ∩ {ω | τ ω + b ≤ q n}) := by
    ext ⟨t,ω⟩
    simp only [mem_ofPred_eq,mem_iUnion,mem_prod,mem_inter_iff,mem_Ioi]
    constructor
    · rintro ⟨h,hb⟩
      obtain ⟨_,⟨n,rfl⟩,hs,ht⟩ := (denseRange_denseSeq ℝ≥0).exists_between h
      exact ⟨n,ht,hb,hs.le⟩
    · rintro ⟨n,ht,hb,hs⟩
      exact ⟨hs.trans_lt ht,hb⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_predictable_Ioi_prod
  simpa only [WithTop.coe_le_coe] using (((stopping hτ b).measurableSet B).mp hB).2 (q n)

include hτ in
lemma after_cut :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} := by
  simpa only [add_zero,mem_univ,and_true] using after_event hτ 0 MeasurableSet.univ

/-- A dummy value before the cut avoids reading the future initial sigma field there. -/
lemma elapsed_map (ω₀ : Ω) :
    Measurable[F.predictable,(filtration hτ).predictable]
      (fun p : ℝ≥0 × Ω => if τ p.2 < p.1 then (p.1 - τ p.2,p.2) else (0,ω₀)) := by
  let f := fun p : ℝ≥0 × Ω => if τ p.2 < p.1 then (p.1 - τ p.2,p.2) else (0,ω₀)
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro B _
    change MeasurableSet[F.predictable] (f ⁻¹' ({0} ×ˢ B))
    by_cases h : ω₀ ∈ B
    · convert (after_cut hτ).compl using 1
      ext p
      by_cases hp : τ p.2 < p.1
      · simp [f,hp,(tsub_pos_of_lt hp).ne']
      · simp [f,hp,h]
    · convert (@MeasurableSet.empty (ℝ≥0 × Ω) F.predictable) using 1
      ext p
      by_cases hp : τ p.2 < p.1
      · simp [f,hp,(tsub_pos_of_lt hp).ne']
      · simp [f,hp,h]
  · intro b B hb
    change MeasurableSet[F.predictable] (f ⁻¹' (Ioi b ×ˢ B))
    convert after_event hτ b hb using 1
    ext p
    by_cases hp : τ p.2 < p.1
    · simp [f,hp,lt_tsub_iff_right,add_comm b]
    · have hn : ¬ τ p.2 + b < p.1 := fun h => hp (le_self_add.trans_lt h)
      simp [f,hp,hn]

lemma back_pred (hg : MarkedPredictable (filtration hτ) g) :
    MarkedPredictable F (back τ g) := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    intro B _
    convert (@MeasurableSet.empty ((ℝ≥0 × Ω) × ℝ × ℝ) (F.predictable.prod inferInstance)) using 1
    ext p
    exact isEmptyElim p.1.2
  | inr h =>
    obtain ⟨ω₀⟩ := h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm := Measurable.comp hg (((elapsed_map hτ ω₀).comp measurable_fst).prodMk measurable_snd)
    have ha : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ × ℝ | τ p.1.2 < p.1.1} :=
      measurable_fst (β := ℝ × ℝ) (after_cut hτ)
    unfold MarkedPredictable
    convert hm.indicator ha using 1
    funext p
    by_cases hp : τ p.1.2 < p.1.1 <;> simp [indicator,back,hp]


lemma intensity_future (α : Index) (r : ℝ≥0) :
    Measure.map (translate r) (intensity α) =
      (intensity α).restrict {p : Point | r < p.1} := by
  have he := congrArg (Measure.map (translate r)) (intensity_shift α r)
  have him : translate r '' {p : Point | 0 < p.1} = {p : Point | r < p.1} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact lt_add_of_pos_right r (show 0 < q.1 from hq)
    · intro hp
      exact ⟨(p.1-r,p.2),tsub_pos_of_lt (show r < p.1 from hp),by
        simp [translate,add_tsub_cancel_of_le (show r < p.1 from hp).le]⟩
  rw [(translate_embed r).restrict_comap,(translate_embed r).map_comap,
    Measure.restrict_restrict (translate_embed r).measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _),him] at he
  exact he.symm

omit [IsProbabilityMeasure μ] in
lemma back_energy (μ : Measure Ω) (α : Index) (hg : MarkedPredictable (filtration hτ) g)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0) :
    (∫⁻ z, ENNReal.ofReal (back τ g z ^ 2) ∂μ.prod (intensity α)) =
      ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ.prod (intensity α) := by
  rw [lintegral_prod _ (((back_pred hτ hg).measurable.pow_const 2).ennreal_ofReal.aemeasurable),
    lintegral_prod _ ((hg.measurable.pow_const 2).ennreal_ofReal.aemeasurable)]
  apply lintegral_congr
  intro ω
  let f := fun p => ENNReal.ofReal (back τ g (ω,p)^2)
  have he : {p : Point | τ ω < p.1}.indicator f = f := by
    funext p
    by_cases hp : τ ω < p.1 <;> simp [indicator,hp,f,back]
  have hh := (translate_embed (τ ω)).lintegral_map (μ := intensity α) f
  rw [intensity_future,← lintegral_indicator (measurableSet_lt measurable_const measurable_fst),
    he] at hh
  refine hh.trans (lintegral_congr fun p => ?_)
  exact congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) (congrFun (shift_back τ h0) (ω,p))

omit [IsProbabilityMeasure μ] in
theorem back_square (hg : MarkedPredictable (filtration hτ) g)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0) (hf : MemLp g 2 (μ.prod (intensity α))) :
    MemLp (back τ g) 2 (μ.prod (intensity α)) := by
  have hm := (back_pred hτ hg).measurable
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _),back_energy hτ μ α hg h0]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp hf.integrable_sq.2



omit [IsProbabilityMeasure μ] in
lemma back_cost (τ : Ω → ℝ≥0) (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hg : LocalCost α μ g) : LocalCost α μ (back τ g) := by
  intro u
  filter_upwards [hg u] with ω hw
  have he := spent_shift α (back τ g) τ ω u
  rw [shift_back τ h0] at he
  rw [he] at hw
  have hm : MeasurableSet {p : Point | τ ω < p.1} := measurableSet_lt measurable_const measurable_fst
  let f := fun p => cost (back τ g (ω,p))
  have hf : f = {p : Point | τ ω < p.1}.indicator f := by
    funext p
    by_cases hp : τ ω < p.1 <;> simp [indicator,f,back,hp]
  change (∫⁻ p in {p : Point | p.1 ≤ u}, f p ∂intensity α) < ∞
  rw [hf,lintegral_indicator hm,Measure.restrict_restrict hm]
  apply lt_of_le_of_lt _ hw
  apply lintegral_mono_set
  intro p hp
  exact ⟨hp.1,le_trans hp.2 (show u ≤ τ ω + u from le_add_self)⟩

variable [F.IsRightContinuous] [F.IsComplete μ]

/-- The jump sum and its compensator on the same marked measure, before taking a limit. -/
theorem future_raw (N : MarkedPRM α μ F) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :
    (∫ p in {p : Point | p.1 ≤ t}, shifted τ g (ω,p) ∂(randomPRM N hτ).N ω) =
      (∫ p in {p : Point | τ ω < p.1 ∧ p.1 ≤ τ ω + t}, g (ω,p) ∂N.N ω) ∧
    (∫ p in {p : Point | p.1 ≤ t}, shifted τ g (ω,p) ∂intensity α) =
      (∫ p in {p : Point | τ ω < p.1 ∧ p.1 ≤ τ ω + t}, g (ω,p) ∂intensity α) := by
  have he (ν : Measure Point) := (translate_embed (τ ω)).integral_map
    (μ := ((ν.comap (translate (τ ω))).restrict {p : Point | 0 < p.1}).restrict
      {p : Point | p.1 ≤ t}) (fun p => g (ω,p))
  have ha := he (N.N ω)
  have hb := he (intensity α)
  rw [map_shift] at ha hb
  rw [intensity_shift] at hb
  exact ⟨ha.symm,hb.symm⟩

theorem simple_restart (N : MarkedPRM α μ F) (hg : SimpleWindow α F g) :
    ∀ᵐ ω ∂μ, ∀ t, (randomPRM N hτ).value (shifted τ g) t ω =
      N.value g (τ ω + t) ω - N.value g (τ ω) ω :=
  value_shift (D := N) (E := randomPRM N hτ) (τ := τ) (fun _ => rfl) hg

theorem integral_restart (N : MarkedPRM α μ F) (hg : MarkedPredictable (filtration hτ) g)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0) (hc : LocalCost α μ g) :
    ∃ I, Compensated N (back τ g) I ∧ Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      Compensated (randomPRM N hτ) g (fun t ω => I (τ ω+t) ω - I (τ ω) ω) := by
  obtain ⟨I,hi,ha,_,hd⟩ := (N.exists_compensated_iff (back_pred hτ hg)).mpr (back_cost τ h0 hc)
  refine ⟨I,hi,ha,hd,?_⟩
  have hh := compensated_shift (E := randomPRM N hτ) hτ hi (fun _ => rfl)
  rwa [shift_back τ h0] at hh


end Unified.Theory11
