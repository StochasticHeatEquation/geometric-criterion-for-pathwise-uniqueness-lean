import Unified.Local20.JumpLayer
import Unified.Local20.JumpWindow

/-! Keep the actual set of marks inside the capped predictable cost.
Replacing it by the full stable clock too early loses convergence of
the omitted low and high mark bands. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set Point}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {H : ℝ≥0 → Ω → ℝ → Hilbert} {M : ℝ≥0 → Ω → Hilbert}

def amplitude (H : ℝ≥0 → Ω → ℝ → Hilbert) (ω : Ω) (s : ℝ≥0) (z : ℝ) :=
  ‖H s ω z‖

def scaledSlice (H : ℝ≥0 → Ω → ℝ → Hilbert) (S : Set Point) (l : ℝ) (z : Ω × Point) :=
  markedSlice (amplitude H) 0 1 S z / (l/2)

omit m [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
private theorem risk_projection (e : HilbertBasis ι ℝ Hilbert) (u : Finset ι)
    (H : ℝ≥0 → Ω → ℝ → Hilbert) (S : Set Point) (l : ℝ) (ω : Ω) :
    let K := fun (i : u) ω s y => Tail.component e H i.val s ω y
    spent a (fun z => Real.sqrt (∑ i : u, (markedSlice (K i) 0 1 S z)^2) / (l/2)) ω 1 ≤
      spent a (scaledSlice H S l) ω 1 := by
  intro K
  refine lintegral_mono fun p => ?_
  have he : Real.sqrt (∑ i : u, (Tail.component e H i.val p.1 ω p.2.1)^2) ≤
      ‖H p.1 ω p.2.1‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
    exact (Finset.sum_finset_coe (fun i => (Tail.component e H i p.1 ω p.2.1)^2) u).trans_le
      (Tail.bessel e u _)
  have hh : ‖Real.sqrt (∑ i : u, (markedSlice (K i) 0 1 S (ω,p))^2) / (l/2)‖ₑ ≤
      ‖scaledSlice H S l (ω,p)‖ₑ := by
    rw [slice_norm,scaledSlice]
    simp only [Real.eNorm_eq_ofReal_abs,abs_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    by_cases hp : p ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
    · simp only [markedSlice,indicator_of_mem hp,amplitude,abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    · simp [markedSlice,hp]
  exact min_le_min (pow_le_pow_left₀ zero_le hh 2) hh

theorem jump_risk (j : Tail.Jump e D H 0 1 S M) {l : ℝ} (hl : 0 < l) :
    P {ω | ENNReal.ofReal l < ‖M 1 ω‖ₑ} ≤ 400 * risk a P (scaledSlice H S l) 1 := by
  classical
  have hG : MeasurableSet[F 0] (univ : Set Ω) := MeasurableSet.univ
  have hu : P (univ ∩ {ω | ENNReal.ofReal l < Tail.peak (Tail.size M) 1 ω}) ≤
      400 * risk a P (scaledSlice H S l) 1 := by
    apply Tail.transfer_prob e (c := fun i t ω => ⟪e i,M t ω⟫_ℝ)
      (ae_of_all _ fun _ _ _ => rfl) hl
    intro u
    let K := fun (i : u) ω s y => Tail.component e H i.val s ω y
    let I := fun (i : u) t ω => ⟪e i,M t ω⟫_ℝ
    have hi (i : u) : Compensated D (markedSlice (K i) 0 1 S) (I i) := j.2.2 i.val
    have hz (i : u) (z : Ω × Point) (ht : z.2.1 ≤ 0) : markedSlice (K i) 0 1 S z = 0 :=
      indicator_of_notMem (fun (hp : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1) =>
        ht.not_gt hp.2.1) _
    have hb := tail_proj_sum hi hG hz 1 (half_pos hl)
    have hs (t : ℝ≥0) (ω : Ω) : (∑ i : u, (I i t ω)^2) = ∑ i ∈ u, ⟪e i,M t ω⟫_ℝ ^ 2 :=
      Finset.sum_finset_coe (fun i => ⟪e i,M t ω⟫_ℝ ^ 2) u
    simp_rw [← hs]
    refine (sign_events I 1 hl).trans ((ENNReal.div_le_iff (by positivity)
      (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right hb 16).trans ?_))
    rw [Measure.restrict_univ]
    have he := lintegral_mono (μ := P) fun ω =>
      min_le_min (le_refl (1:ℝ≥0∞)) (risk_projection (a := a) e u H S l ω)
    refine (mul_le_mul_right (mul_le_mul_right he _) _).trans_eq ?_
    unfold risk
    ring
  rw [univ_inter] at hu
  refine (measure_mono ?_).trans hu
  intro ω hw
  have ht : ‖M 1 ω‖ₑ ≤ Tail.peak (Tail.size M) 1 ω := le_iSup₂_of_le 1 le_rfl le_rfl
  exact lt_of_lt_of_le hw ht

end Unified.Local20.Band

#check Unified.Local20.Band.risk_projection
#print axioms Unified.Local20.Band.risk_projection
#check Unified.Local20.Band.jump_risk
#print axioms Unified.Local20.Band.jump_risk
