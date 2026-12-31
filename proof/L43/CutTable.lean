import L43.BandEncoding

/-! Subtracting the two test readings cancels every insertion exactly at
the terminal time. This uses the value of the damping factor at zero
elapsed time, with no atomlessness assumption. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

def extraRead (T : ℝ≥0) (I : Inserts F n) (ω : Ω) (φ : ST → ℝ) :=
  ∑ i, if I.time i ω < (T : WithTop ℝ≥0) then
    impulseTest φ (I.time i ω) (I.mass i ω) else 0

theorem cut_extra {φ : ST → ℝ} (h : beforeTest S φ) (hS : S ≤ T)
    (I : Inserts F n) (ω : Ω) (d : ℝ) :
    extraRead T I ω φ - extraRead T I ω (damped d S φ) =
    extraRead S I ω φ - extraRead S I ω (damped d S φ) := by
  unfold extraRead
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : I.time i ω < (S : WithTop ℝ≥0)
  · have ht' := ht.trans_le (WithTop.coe_le_coe.mpr hS)
    simp only [ite_eq_left ht,ite_eq_left ht']
  rw [ite_eq_right ht,ite_eq_right ht,sub_self]
  by_cases hh : I.time i ω < (T : WithTop ℝ≥0)
  · rw [ite_eq_left hh,ite_eq_left hh,sub_eq_zero]
    have hno : I.time i ω ≠ ⊤ := ne_top_of_lt hh
    have hle : S ≤ (I.time i ω).untopA := by
      rw [← WithTop.coe_le_coe,WithTop.untopA_eq_untop hno,WithTop.coe_untop]
      exact le_of_not_gt ht
    apply integral_congr_ae
    filter_upwards with y
    rcases hle.eq_or_lt with e|e
    · rw [← e,damped_now]
    rw [h _ e,(h.damp d) _ e]
  rw [ite_eq_right hh,ite_eq_right hh,sub_self]

include hu in
omit [IsProbabilityMeasure P] in
theorem tagged_test {N : Measure Point} {ω : Ω} {φ : ST → ℝ} (hS : S ≤ T)
    (h : beforeTest S φ) (hf : Measurable φ) (hb' : ∀ x, ‖φ x‖ ≤ 1)
    (hm : Measurable (deposit c u ω))
    (hi : IntegrableOn (deposit c u ω) (active T U δ M) N)
    (hd : 0 < δ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :
    testTotal (ξ ω) T (combined (N.restrict (active T U δ M)) (extras T I ω))
      (tagged (deposit c u ω)) 0 φ =
    startRead ξ φ ω + markRead N S U δ M c u ω φ + extraRead T I ω φ := by
  have ha : ∀ᵐ p ∂N.restrict (active T U δ M), p.2.2 ≠ 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp
    exact (hd.trans hp.2.2.1).ne'
  have hcut := cut_total hu hS h N δ M ξ 0 c u ω
  rw [combined_test hf hb' hm hi ha]
  have he : funded ξ 0 S φ ω = startRead ξ φ ω := by simp [funded,sourceRead]
  exact congrArg (· + extraRead T I ω φ)
    (hcut.trans (congrArg (· + markRead N S U δ M c u ω φ) he))

end Unified.Theory11.BandClosure
