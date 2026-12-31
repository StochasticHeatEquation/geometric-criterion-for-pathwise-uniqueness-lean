import Unified.Local17.PhysicalHit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Process.Filtration

open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical

/-- The same window on the full space. For positive M it omits the zero state. -/
def lateBox (M : ℝ) : Set FM := {μ | moment μ 128 ≤ M ∧ M⁻¹ ≤ moment μ 1}

theorem lateBox_meas (M : ℝ) : MeasurableSet (lateBox M) :=
  (measurableSet_le (moment_meas (by norm_num : (0:ℝ) < 128)) measurable_const).inter
    (measurableSet_le measurable_const (moment_meas zero_lt_one))

theorem lateBox_zero {M : ℝ} (hm : 0 < M) : (0 : FM) ∉ lateBox M := by
  intro h
  have hz : moment (0 : FM) 1 = 0 := by simp [moment]
  exact (inv_pos.mpr hm).not_ge (h.2.trans_eq hz)

abbrev lateV := restoreZero (0:FM) V

theorem lateV_meas : Measurable lateV :=
  restore_meas (measurable_weight my mz (1/4) 8)

theorem lateV_nonneg (μ : FM) : 0 ≤ lateV μ := by
  by_cases h : μ = 0
  · simp [h,lateV]
  let x : State := ⟨μ,h⟩
  exact (weight_pos yp zn (1/4) 8 x).le.trans_eq (restoreZero_val V x).symm

variable {K : Law} {k b M q r C : ℝ}

/-- The zero row and the nonzero transition are treated by the same iterate. -/
theorem late_growth (hb : 0 < b) (hz : heatRead K b 0)
    (hg : ∀ n : ℕ, ∀ x, (act (transition K k b))^[n] V x ≤ C * r^n * V x)
    (n : ℕ) (μ : FM) :
    (act (full K k b))^[n] lateV μ ≤ C * r^n * lateV μ := by
  rw [lateV,full_iterate hb hz]
  by_cases h : μ = 0
  · simp [h]
  let x : State := ⟨μ,h⟩
  change restoreZero 0 _ x.val ≤ _ * restoreZero 0 _ x.val
  rw [restoreZero_val,restoreZero_val]
  exact hg n x

theorem late_off (hb : 0 < b) (hz : heatRead K b 0)
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (μ : FM) (hμ : μ ∉ lateBox M) :
    act (full K k b) lateV μ ≤ q * lateV μ := by
  rw [lateV,full_restored (f:=V) hb hz (measurable_weight my mz (1/4) 8)]
  by_cases h : μ = 0
  · simp [h]
  let x : State := ⟨μ,h⟩
  change restoreZero 0 _ x.val ≤ _ * restoreZero 0 _ x.val
  rw [restoreZero_val,restoreZero_val]
  exact off x hμ

theorem late_integrable (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : 0 ≤ q)
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (n : ℕ) (μ : FM) :
    Integrable ((act (full K k b))^[n] lateV) (full K k b μ) := by
  obtain ⟨iv,B,hB,step⟩ := drift_step hb law hm hq off
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  have it := iterate_bound mv (fun x => (weight_pos yp zn (1/4) 8 x).le)
    (fun _ => le_rfl) iv hB step n
  rw [lateV,full_iterate hb.1 (law 0)]
  exact restored_integrable hb.1 (law 0) it.1 (fun x => (it.2 x).2) μ

variable {Ω : Type*} [m : MeasurableSpace Ω] {p : Measure Ω} {F : Filtration ℕ m}
    {X : ℕ → Ω → FM}

/-- Conditional Markov identity tested against a past event. The filtration may
include the histories of the other centers. No independence across centers. -/
def CenterChain (p : Measure Ω) (F : Filtration ℕ m) (X : ℕ → Ω → FM)
    (Q : Kernel FM FM) (x : FM) : Prop :=
  (∀ i, Measurable[F i] (X i)) ∧ (∀ᵐ ω ∂p, X 0 ω = x) ∧
  ∀ i (A : Set Ω), MeasurableSet[F i] A → ∀ f : FM → ℝ≥0∞, Measurable f →
    (∫⁻ ω in A, f (X (i+1) ω) ∂p) =
      ∫⁻ ω in A, ∫⁻ y, f y ∂Q (X i ω) ∂p

/-- Conditional hit bound in its integrated form, including the zero state. -/
def CellBound (p : Measure Ω) (F : Filtration ℕ m) (X : ℕ → Ω → FM)
    (n : ℕ) (H : Set Ω) (D : ℝ) : Prop :=
  ∀ A, MeasurableSet[F n] A → p (A ∩ H) ≤
    ENNReal.ofReal D * ∫⁻ ω in A, ENNReal.ofReal (lateV (X n ω)) ∂p

def lateMiss (X : ℕ → Ω → FM) (M : ℝ) (s l : ℕ) : Set Ω :=
  {ω | ∀ i ∈ Ico s (s+l), X i ω ∉ lateBox M}

omit m in
theorem lateMiss_succ (X : ℕ → Ω → FM) (M : ℝ) (s l : ℕ) :
    lateMiss X M s (l+1) = lateMiss X M s l ∩ (X (s+l) ⁻¹' (lateBox M)ᶜ) := by
  ext ω
  constructor
  · intro h
    exact ⟨fun i hi => h i ⟨hi.1,lt_trans hi.2 (by omega)⟩,h (s+l) ⟨by omega,by omega⟩⟩
  · rintro ⟨h,h'⟩ i ⟨hi,hj⟩
    by_cases he : i = s+l
    · subst i
      exact h'
    exact h i ⟨hi,by omega⟩

theorem lateMiss_meas (hx : ∀ i, Measurable[F i] (X i)) (M : ℝ) (s l : ℕ) :
    MeasurableSet[F (s+l)] (lateMiss X M s l) := by
  induction l with
  | zero => simp [lateMiss]
  | succ l ih =>
    rw [lateMiss_succ]
    exact F.mono (show s+l ≤ s+(l+1) by omega) _
      (ih.inter (hx _ (lateBox_meas M).compl))

end Unified.Local17.Physical

#check Unified.Local17.Physical.lateBox
#print axioms Unified.Local17.Physical.lateBox
#check Unified.Local17.Physical.lateBox_meas
#print axioms Unified.Local17.Physical.lateBox_meas
#check Unified.Local17.Physical.lateBox_zero
#print axioms Unified.Local17.Physical.lateBox_zero
#check Unified.Local17.Physical.lateV
#print axioms Unified.Local17.Physical.lateV
#check Unified.Local17.Physical.lateV_meas
#print axioms Unified.Local17.Physical.lateV_meas
#check Unified.Local17.Physical.lateV_nonneg
#print axioms Unified.Local17.Physical.lateV_nonneg
#check Unified.Local17.Physical.late_growth
#print axioms Unified.Local17.Physical.late_growth
#check Unified.Local17.Physical.late_off
#print axioms Unified.Local17.Physical.late_off
#check Unified.Local17.Physical.late_integrable
#print axioms Unified.Local17.Physical.late_integrable
#check Unified.Local17.Physical.CenterChain
#print axioms Unified.Local17.Physical.CenterChain
#check Unified.Local17.Physical.CellBound
#print axioms Unified.Local17.Physical.CellBound
#check Unified.Local17.Physical.lateMiss
#print axioms Unified.Local17.Physical.lateMiss
#check Unified.Local17.Physical.lateMiss_succ
#print axioms Unified.Local17.Physical.lateMiss_succ
#check Unified.Local17.Physical.lateMiss_meas
#print axioms Unified.Local17.Physical.lateMiss_meas
