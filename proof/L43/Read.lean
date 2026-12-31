import Unified.Theory10.BandPair

/-! Scalarize the same physical PRM and the upper-tail compensator.
The test may be any element of the ambient space, including a truncated
basis function. No expectation of the path energy is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

namespace BandClosure

def probe (A : Heat) (S : ℝ≥0) (x : Space) (q : ℝ≥0 × ℝ) : ℝ :=
  ⟪x,A.atom S q.1 q.2⟫

theorem probe_meas (S : ℝ≥0) (x : Space) : Measurable (probe A S x) :=
  (show Measurable (fun y : Space => ⟪x,y⟫) by fun_prop).comp (A.meas S)

theorem probe_bound (S : ℝ≥0) (x : Space) (q : ℝ≥0 × ℝ) :
    ‖probe A S x q‖ ≤ ‖x‖ * heatNorm S := by
  rw [probe,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left
    (A.le q.2 (show (0 : ℝ≥0) ≤ q.1 from bot_le)
      (show S ≤ 0 + S by simp)) (norm_nonneg _))

omit m in
theorem probe_mark {δ : ℝ} (hd : 0 ≤ δ) (x : Space) :
    markedSlice (fun ω s y => ⟪x,drive A S c u s ω y⟫)
      0 S (bandSet U (Ioc δ M)) = bandNoise S U δ M c u (probe A S x) := by
  funext z
  have e : bandSet U (Ioc δ M) ∩ Prod.fst ⁻¹' Ioc 0 S =
      Ioc 0 S ×ˢ U ×ˢ Ioc δ M :=
    Set.ext fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [markedSlice,bandNoise,markPart,e]
  by_cases hz : z.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc δ M
  · rw [indicator_of_mem hz,indicator_of_mem hz,max_eq_left (hd.trans hz.2.2.1.le),
      mul_comm,drive,ite_eq_left hz.1.1,real_inner_smul_right]
    rfl
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

include hu hb hc in
omit [IsProbabilityMeasure P] in
theorem probe_drift (a : Index) (M : ℝ) (hS : S ≤ T)
    (hp : PredictableField F u) (hf : Square P T univ u) (x : Space) :
    (fun ω => ⟪x,vectorDrift a S U M (drive A S c u) ω⟫) =ᵐ[P]
      tailRead a S U M c u (probe A S x) := by
  let := finite_box hb S
  filter_upwards [drive_mem hu A hc hp hf hS] with ω hw
  unfold box at hw
  rw [vectorDrift,real_inner_smul_right,← integral_inner (hw.integrable one_le_two),
    tailRead,tailDrift]
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hu)] with q hq
  rw [vecTest,drive,ite_eq_left hq.1.1,real_inner_smul_right]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]
    {X : ℝ≥0 → Ω → Space} {J : ℕ → ℝ≥0 → Ω → Space}

include hu hb hc in
theorem probe_jump {δ : ℝ} (hd : 0 ≤ δ) (hS : S ≤ T)
    (hp : PredictableField F u) (hf : Square P T univ u)
    (hj : Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc δ M)) X)
    (x : Space) :
    Compensated D (bandNoise S U δ M c u (probe A S x)) (fun t ω => ⟪x,X t ω⟫) := by
  rw [← probe_mark A hd x]
  exact hj.scalarize (drive_pred A hc hp S) (measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb a (drive_supp A hc S u) (drive_mem hu A hc hp hf hS)) x

include hu hb hm hc in
theorem probe_limits (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hp : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    (hj : ∀ j, Jump Conv.basis D (drive A S c (H j)) 0 S (bandSet U (Ioc (ε j) M)) (J j))
    (hx : Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc 0 M)) X)
    (x : Space) :
    TendstoInMeasure P (fun j ω => ⟪x,J j S ω⟫) atTop (fun ω => ⟪x,X S ω⟫) ∧
    TendstoInMeasure P (fun j ω => ⟪x,vectorDrift a S U M (drive A S c (H j)) ω⟫)
      atTop (fun ω => ⟪x,vectorDrift a S U M (drive A S c u) ω⟫) := by
  constructor
  · exact band_jump_limit D hu hm hc (J := fun j t ω => ⟪x,J j t ω⟫)
      (J₀ := fun t ω => ⟪x,X t ω⟫) hS hh (probe_meas A S x) (probe_bound A S x)
      hp he (fun j => probe_jump D hu hb A hc (hp j) hS (hh.pred j) (hh.sq j) (hj j) x)
      (probe_jump D hu hb A hc le_rfl hS hh.target hh.finite hx x)
  · exact (tail_read_limit hu hb hc a M hS hh (probe_meas A S x) (probe_bound A S x)).congr
      (fun j => (probe_drift hu hb A hc a M hS (hh.pred j) (hh.sq j) x).symm)
      (probe_drift hu hb A hc a M hS hh.target hh.finite x).symm

include hu hb hm hc in
theorem corrected_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hp : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    (hj : ∀ j, Jump Conv.basis D (drive A S c (H j)) 0 S (bandSet U (Ioc (ε j) M)) (J j))
    (hx : Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc 0 M)) X)
    (x : Space) :
    TendstoInMeasure P
      (fun j ω => ⟪x,J j S ω - vectorDrift a S U M (drive A S c (H j)) ω⟫)
      atTop (fun ω => ⟪x,X S ω - vectorDrift a S U M (drive A S c u) ω⟫) := by
  obtain ⟨h1,h2⟩ := probe_limits D hu hb hm A hc hS hh hp he hj hx x
  simpa only [zero_add,inner_sub_right] using common_shift h1 h2 (fun _ => 0)

end BandClosure
end Unified.Theory11

#print axioms Unified.Theory11.BandClosure.probe_limits
#print axioms Unified.Theory11.BandClosure.corrected_limit
