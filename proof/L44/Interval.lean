import L44.Splice

/-! Absolute-time reading of a restarted killed solution. No expected
clock bound is used. The compensated integral is first constructed in
absolute time from pathwise square integrability and then identified
after shifting the actual PRM. -/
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


variable {l h s : ℝ≥0} {X Z : ℝ≥0 → Law Ω}
  {w : ℝ≥0 → Ω → ℝ → ℝ}

def absoluteMark (l t : ℝ≥0) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (f : ℝ≥0 × ℝ → ℝ) :=
  (futureSet l univ).indicator (markPart t U (Ioi 0) (weighted c u f))

def Step (l t : ℝ≥0) (I : ℝ × ℝ) (U : Set ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Law Ω) : Prop :=
  ∀ s ∈ Ioc l t, ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
    let f := (openInterval I).test Wiener s φ
    ∃ J, Compensated D (absoluteMark l s U c u f) J ∧
      ∀ᵐ ω ∂P, evaluate (X s) φ ω = massRead f l (X l ω) + J s ω

theorem shift_test (V : Theory10.Window) (l s t : ℝ≥0) (x : ℝ) (φ : ℝ → ℝ) :
    V.test Wiener (l+t) φ (l+s,x) = V.test Wiener t φ (s,x) := by
  simp [Theory10.Window.test,Theory10.Window.lag,add_sub_add_left_eq_sub]

omit m in
theorem shift_reference (V : Theory10.Window) (l t : ℝ≥0) (φ : ℝ → ℝ)
    (μ : FiniteMeasure ℝ) :
    massRead (V.test Wiener t φ) 0 μ = massRead (V.test Wiener (l+t) φ) l μ := by
  apply integral_congr_ae
  filter_upwards with x
  simpa only [add_zero] using (shift_test V l 0 t x φ).symm

omit m in
theorem shift_marks (V : Theory10.Window) (l t : ℝ≥0) (φ : ℝ → ℝ) (U : Set ℝ)
    (c u w : ℝ≥0 → Ω → ℝ → ℝ) :
    Shift.shifted (fun _ => l)
      (absoluteMark l (l+t) U c (appendAt l u w) (V.test Wiener (l+t) φ)) =
    markPart t U (Ioi 0) (weighted (later l c) w (V.test Wiener t φ)) := by
  funext z
  have ht : l < l+z.2.1 ↔ 0 < z.2.1 := by simp
  by_cases h : 0 < z.2.1
  · have h' := lt_of_le_of_lt (show 0 ≤ l from bot_le) (ht.mpr h)
    have e : (l+z.2.1,z.2.2) ∈ Ioc 0 (l+t) ×ˢ U ×ˢ Ioi 0 ↔
        z.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi 0 := by
      exact ⟨fun hp => ⟨⟨h,le_of_add_le_add_left hp.1.2⟩,hp.2⟩,
        fun hp => ⟨⟨h',add_le_add_right hp.1.2 _⟩,hp.2⟩⟩
    by_cases hz : z.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi 0
    · have h0 : (z.1,Shift.translate l z.2) ∈ futureSet l univ := ⟨ht.mpr h,trivial⟩
      have h1 : Shift.translate l z.2 ∈ Ioc 0 (l+t) ×ˢ U ×ˢ Ioi 0 := e.mpr hz
      rw [Shift.shifted,absoluteMark,indicator_of_mem h0,markPart,indicator_of_mem h1,
        markPart,indicator_of_mem hz]
      simp only [Shift.translate,weighted,scalarRead,backward,after_cut l u w h,shift_test,later]
    have h0 : (z.1,Shift.translate l z.2) ∈ futureSet l univ := ⟨ht.mpr h,trivial⟩
    have h1 : Shift.translate l z.2 ∉ Ioc 0 (l+t) ×ˢ U ×ˢ Ioi 0 := mt e.mp hz
    rw [Shift.shifted,absoluteMark,indicator_of_mem h0,markPart,indicator_of_notMem h1,
      markPart,indicator_of_notMem hz]
  simp [Shift.shifted,Shift.translate,absoluteMark,futureSet,markPart,indicator,ht,h,mem_prod,mem_Ioc]

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem absolute_integral (l s : ℝ≥0) (hp : PredictableField F u) (hs : Square P s univ u)
    {f : ℝ≥0 × ℝ → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    ∃ J, Compensated D (absoluteMark l s U c u f) J ∧ ∀ ω, J l ω = 0 := by
  have hz : ∀ s ω y, y ∉ U → stateRead (backward c f) u s ω y = 0 := by
    intro t ω y hy
    simp [stateRead,backward,hc.supp _ _ _ hy]
  obtain ⟨J,hJ⟩ := jump_exists realBasis D (backward_pred hc hp hf)
    (show MeasurableSet (bandSet U (Ioi 0)) from measurable_snd (hu.prod measurableSet_Ioi))
    (jump_clock hu hb a hz (backward_sq hc hp hs hf hB))
  exact ⟨_,(real_jump D Subset.rfl hJ).after l,fun ω => by simp⟩

include hu hb hc in
theorem step_from_shift (hp : PredictableField F (appendAt l u w))
    (hs : Square P (l+h) univ (appendAt l u w))
    (hz : ∀ s, 0 < s → s ≤ h →
      FullFormulas (Shift.prm D l) s U (later l c) w (Z s)
        ((openInterval I).test Wiener s)
        (densityStart s ((openInterval I).test Wiener s) (X l) 0)) :
    Step D l (l+h) I U c (appendAt l u w) (appendAt l X Z) := by
  intro t ht φ hφ B hB
  obtain ⟨s,es⟩ := exists_add_of_le ht.1.le
  subst t
  have hpos : 0 < s := by simpa using ht.1
  have hle : s ≤ h := le_of_add_le_add_left ht.2
  let V := openInterval I
  obtain ⟨J,hJ,h0⟩ := absolute_integral D hu hb hc l (l+s) hp
    (hs.mono fun _ e => e.mono_measure (box_mono ht.2 _))
    (V.test_meas Wiener _ hφ) (V.test_bound Wiener _ hB)
  refine ⟨J,hJ,?_⟩
  have hi := Shift.compensated_shift (τ := fun _ => l)
    (isStoppingTime_const F l) hJ (E := Shift.prm D l) (fun _ => rfl)
  rw [shift_marks] at hi
  obtain ⟨K,hK,hread⟩ := hz s hpos hle φ hφ B hB
  filter_upwards [hread,hK.unique hi] with ω he h
  rw [after_cut l X Z hpos,earlier X Z (le_refl l),he,h s,h0,sub_zero]
  simp only [densityStart,Pi.add_apply,sourceRead,Pi.zero_apply,zero_mul,integral_zero,add_zero,startRead,
    shift_reference (openInterval I) l s φ]

end Unified.DotTakeover.L44
