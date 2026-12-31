import L43.TableStart

/-! Recover the absolute-time integral with the original predictable
coefficient and all positive marks. The function E supplies the additive
input after the closed past and up to the deterministic terminal prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

variable {w : ℝ≥0 → Ω → ℝ → ℝ} {Z : ℝ≥0 → Law Ω}
    {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}

def ForcedStep (l t : ℝ≥0) (O : ℝ × ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Law Ω) (E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ s ∈ Ioc l t, ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
    let f := (openInterval O).test Wiener s φ
    ∃ J, Compensated D (absoluteMark l s univ c u f) J ∧
      ∀ᵐ ω ∂P, evaluate (X s) φ ω = (massRead f l (X l ω) + E s φ ω) + J s ω

include hu hb in
theorem actual_integral (l : ℝ≥0) (pc : PredictableField F c)
    {d : ℝ≥0 → Ω → ℝ → ℝ} (hd : Multiplier F U d L)
    (he : SameCoefficient P s univ c U d)
    (hp : PredictableField F u) (hs : Square P s univ u)
    {f : ℝ≥0 × ℝ → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    ∃ J, Compensated D (absoluteMark l s univ c u f) J ∧ ∀ ω, J l ω = 0 := by
  have hz : ∀ s ω y, y ∉ U → stateRead (backward d f) u s ω y = 0 := by
    intro t ω y hy
    simp [stateRead,backward,hd.supp _ _ _ hy]
  obtain ⟨J,hJ⟩ := jump_exists realBasis D (backward_pred hd hp hf)
    (show MeasurableSet (bandSet U (Ioi 0)) from measurable_snd (hu.prod measurableSet_Ioi))
    (jump_clock hu hb a hz (backward_sq hd hp hs hf hB))
  have h1 := raw_test_predictable hd.pred hp hf
  have h2 := raw_test_predictable pc hp hf
  have hj := (real_jump D Subset.rfl hJ).congr_field
    (part_pred MeasurableSet.univ measurableSet_Ioi h2)
    (same_marked_integrand hu MeasurableSet.univ measurableSet_Ioi a h1 h2
      (same_test_version (same_coefficient_symm he) u f))
  exact ⟨_,hj.after l,fun ω => by simp⟩

include hu hb in
theorem absolute_forced (hl : l+h ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hp : PredictableField F (appendAt l u w))
    (hs : Square P (l+h) univ (appendAt l u w))
    (hz : ∀ s, 0 < s → s ≤ h →
      FullFormulas (Shift.prm D l) s univ (later l c) w (Z s)
        ((openInterval O).test Wiener s)
        (fun φ ω => startRead (X l) ((openInterval O).test Wiener s φ) ω + E (l+s) φ ω)) :
    ForcedStep D l (l+h) O c (appendAt l u w) (appendAt l X Z) E := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  intro t ht φ hφ B hB
  obtain ⟨s,rfl⟩ := exists_add_of_le ht.1.le
  have hpos : 0 < s := by simpa using ht.1
  have hle : s ≤ h := le_of_add_le_add_left ht.2
  let V := openInterval O
  obtain ⟨J,hJ,h0⟩ := actual_integral D hu hb l pc hd (same_coefficient_prefix he (ht.2.trans hl))
    hp (hs.mono fun _ e => e.mono_measure (box_mono ht.2 _))
    (V.test_meas Wiener _ hφ) (V.test_bound Wiener _ hB)
  refine ⟨J,hJ,?_⟩
  have hi := Shift.compensated_shift (τ := fun _ => l)
    (isStoppingTime_const F l) hJ (E := Shift.prm D l) (fun _ => rfl)
  rw [shift_marks] at hi
  obtain ⟨K,hK,hread⟩ := hz s hpos hle φ hφ B hB
  filter_upwards [hread,hK.unique hi] with ω hw h
  rw [after_cut l X Z hpos,earlier X Z (le_refl l),hw,h s,h0,sub_zero]
  simp only [startRead,shift_reference (openInterval O) l s φ]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem forced_append (ho : ForcedStep D z.cut z.last z.domain c u X E)
    (he : z.last ≤ l) (w : ℝ≥0 → Ω → ℝ → ℝ) (Z : ℝ≥0 → Law Ω) :
    ForcedStep D z.cut z.last z.domain c (appendAt l u w) (appendAt l X Z) E := by
  intro s hs φ hφ B hB
  have e := hs.2.trans he
  dsimp only
  rw [append_mark _ _ _ e,earlier X Z e,earlier X Z (le_self_add.trans he)]
  exact ho s hs φ hφ B hB

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.absolute_forced
