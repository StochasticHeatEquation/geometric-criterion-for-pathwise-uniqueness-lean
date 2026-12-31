import L44.Inputs

/-! A common stopping rule for two ordered density inputs.
The large density alone controls both L¹ and squared L² costs.
A failed start test puts the stopping time at zero, so the locality
theorem needs no change of measure on the initial event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

open TopologicalSpace

def safe (ξ ν : Law Ω) (k : ℕ) : Set Ω :=
  {ω | ((ξ ω).mass : ℝ) ≤ k ∧ ((ν ω).mass : ℝ) ≤ k}

def fee (x : ℝ) := |x| + x ^ 2

def spend (T : ℝ≥0) (r : Emission Ω) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p in {p : ℝ≥0 × ℝ | p.1 ≤ t}, ‖fee (r (ω,p))‖ₑ ∂box T univ

omit m in
theorem spend_mono (T : ℝ≥0) (r : Emission Ω) (ω : Ω) :
    Monotone (fun t => spend T r t ω) := by
  intro s t h
  exact lintegral_mono' (Measure.restrict_mono_set _ (show
    {p : ℝ≥0 × ℝ | p.1 ≤ s} ⊆ {p : ℝ≥0 × ℝ | p.1 ≤ t} from fun _ hp => hp.trans h)) le_rfl

omit m in
/-- The clock cannot overshoot at the infimum, even on nonintegrable
exceptional paths. No time section carries reference mass. -/
theorem spend_cap (T : ℝ≥0) (r : Emission Ω) : Tail.ClockCap (spend T r) := by
  intro t b ω
  let u := Tail.hit (spend T r) t b ω
  let f := denseSeq ℝ≥0
  let J := {j : ℕ // f j < u}
  let E (j : J) := {p : ℝ≥0 × ℝ | p.1 ≤ f j.val}
  have hd : Directed (· ⊆ ·) E := by
    intro i j
    rcases le_total (f i.val) (f j.val) with h|h
    · exact ⟨j,fun _ hp => hp.trans h,Subset.rfl⟩
    exact ⟨i,Subset.rfl,fun _ hp => hp.trans h⟩
  have he : {p : ℝ≥0 × ℝ | p.1 ≤ u} =ᵐ[box T univ] ⋃ j, E j := by
    filter_upwards [ae_restrict_of_ae (skip_time u)] with p h
    rw [mem_iUnion]
    constructor
    · intro hp
      have hdense : Dense (range f) := denseRange_denseSeq _
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hdense.exists_between (lt_of_le_of_ne hp h)
      exact ⟨⟨i,hj⟩,hi.le⟩
    rintro ⟨j,hj⟩
    exact le_trans hj j.property.le
  change (∫⁻ p in {p : ℝ≥0 × ℝ | p.1 ≤ u}, ‖fee (r (ω,p))‖ₑ ∂box T univ) ≤ b
  rw [Measure.restrict_congr_set he,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun j => Tail.before_hit (X := spend T r) (ω := ω) (t := t) (b := b)
    _ j.property

open Classical in
def common (T : ℝ≥0) (ξ ν : Law Ω) (r : Emission Ω) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  if ω ∈ safe ξ ν k then Tail.hit (spend T r) T k ω else 0

omit m in
theorem common_le (T : ℝ≥0) (ξ ν : Law Ω) (r : Emission Ω) (k : ℕ) (ω : Ω) :
    common T ξ ν r k ω ≤ T := by
  unfold common
  split
  · exact Tail.hit_le ..
  exact bot_le

omit m in
theorem common_budget (T : ℝ≥0) (ξ ν : Law Ω) (r : Emission Ω) (k : ℕ) (ω : Ω) :
    spend T r (common T ξ ν r k ω) ω ≤ k := by
  classical
  unfold common
  split
  · exact spend_cap T r T k ω
  have he : (box T univ).restrict {p : ℝ≥0 × ℝ | p.1 ≤ 0} = 0 := by
    rw [box,Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const)]
    have h : {p : ℝ≥0 × ℝ | p.1 ≤ 0} ∩ (Ioc 0 T ×ˢ (univ : Set ℝ)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hp => hp.2.1.1.not_ge hp.1
    rw [h,Measure.restrict_empty]
  rw [spend,he,lintegral_zero_measure]
  exact bot_le

omit [IsProbabilityMeasure P] in
theorem safe_meas (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (k : ℕ) :
    MeasurableSet[F 0] (safe ξ ν k) :=
  (measurableSet_le (Clock.measurable_mass.comp hx) measurable_const).inter
    (measurableSet_le (Clock.measurable_mass.comp hy) measurable_const)

variable [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsRightContinuous] in
theorem spend_adapted (hr : Density F P T r) : Adapted F (spend T r) := by
  intro t
  let B := {p : ℝ≥0 × ℝ | p.1 ≤ t}
  have hB : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  refine adapted_integral_cost (P := P) (F := F) (S := t)
    (ν := (box T univ).restrict B) (q := fun x => fee (r x))
    ((continuous_abs.measurable.comp hr.meas).add (hr.meas.pow_const 2)) ?_
  filter_upwards [ae_restrict_mem hB,ae_restrict_of_ae
    (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ))] with p ht hT
  have h := (hr.known p.1 hT.1.2 p.2).mono (F.mono ht) le_rfl
  exact (continuous_abs.measurable.comp h).add (h.pow_const 2)

theorem common_stop (data : PairData F P I T ξ ν q r) (k : ℕ) :
    IsStoppingTime F (fun ω => (common T ξ ν r k ω : WithTop ℝ≥0)) := by
  classical
  have hs := Tail.hit_stop (spend_adapted data.right) (Tail.detect_mono (spend_mono T r)) T k
  intro t
  have he : MeasurableSet[F t] (safe ξ ν k) := F.mono bot_le _ (safe_meas data.x data.y k)
  have hset : {ω | (common T ξ ν r k ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      (safe ξ ν k)ᶜ ∪ {ω | (Tail.hit (spend T r) T k ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    by_cases h : ω ∈ safe ξ ν k <;> simp [common,h]
    exact WithTop.coe_le_coe.mpr (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [hset]
  exact he.compl.union (hs t)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem exhaust (data : PairData F P I T ξ ν q r) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∈ safe ξ ν k ∧ common T ξ ν r k ω = T := by
  classical
  filter_upwards [data.right.mass,data.sqRight] with ω hm hs
  have hh : Integrable (fun p => fee (r (ω,p))) (box T univ) :=
    hm.abs.add hs.integrable_sq
  have hf : spend T r T ω ≠ ∞ := (hh.integrableOn (s := {p : ℝ≥0 × ℝ | p.1 ≤ T})).hasFiniteIntegral.ne
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hf
  obtain ⟨l,hl⟩ := exists_nat_gt ((ξ ω).mass : ℝ)
  obtain ⟨m',hm'⟩ := exists_nat_gt ((ν ω).mass : ℝ)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop l,eventually_ge_atTop m']
    with k hk h1 h2
  have h : ω ∈ safe ξ ν k :=
    ⟨hl.le.trans (Nat.cast_le.mpr h1),hm'.le.trans (Nat.cast_le.mpr h2)⟩
  refine ⟨h,le_antisymm (common_le ..) (not_lt.mp ?_)⟩
  rw [common,ite_eq_left h]
  intro hlt
  obtain ⟨s,hst,hk'⟩ := (Tail.hit_lt (le_refl T)).mp hlt
  exact hn.not_ge (((Nat.cast_le.mpr hk).trans hk'.le).trans (spend_mono T r ω hst.le))

def clip (σ : Ω → ℝ≥0) (q : Emission Ω) (p : Ω × ℝ≥0 × ℝ) : ℝ :=
  if p.2.1 ≤ σ p.1 then q p else 0

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem clip_density {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
    (hq : Density F P T q) :
    Density F P T (clip σ q) := by
  have hm : Measurable σ := by
    apply measurable_of_Iic
    intro s
    change MeasurableSet {ω | σ ω ≤ s}
    simpa only [WithTop.coe_le_coe] using (F.le s _ (hσ s))
  refine ⟨Measurable.ite (measurableSet_le measurable_snd.fst (hm.comp measurable_fst))
    hq.meas measurable_const,?_,?_⟩
  · intro t ht y
    have he : MeasurableSet[F t] {ω | t ≤ σ ω} := by
      simpa only [WithTop.coe_le_coe] using hσ.measurableSet_ge t
    exact Measurable.ite he (hq.known t ht y) measurable_const
  filter_upwards [hq.mass] with ω h
  have he : (fun p => clip σ q (ω,p)) =
      {p : ℝ≥0 × ℝ | p.1 ≤ σ ω}.indicator (fun p => q (ω,p)) := by
    funext p
    simp only [clip,indicator,mem_ofPred_eq]
  rw [he]
  exact h.indicator (measurableSet_le measurable_fst measurable_const)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem clip_square (σ : Ω → ℝ≥0)
    (hq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)) :
    ∀ᵐ ω ∂P, MemLp (fun p => clip σ q (ω,p)) 2 (box T univ) := by
  filter_upwards [hq] with ω h
  have he : (fun p => clip σ q (ω,p)) =
      {p : ℝ≥0 × ℝ | p.1 ≤ σ ω}.indicator (fun p => q (ω,p)) := by
    funext p
    simp only [clip,indicator,mem_ofPred_eq]
  rw [he]
  exact h.indicator (measurableSet_le measurable_fst measurable_const).nullMeasurableSet

end Unified.DotTakeover.L44
