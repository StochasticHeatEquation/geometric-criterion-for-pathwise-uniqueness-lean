import Actual.Comparison
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable SheTheorem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F} {I : ℝ≥0 → Ω → ℝ}
    {w : ℝ → ℝ} {idx : Record} {A : Ω → ArrayR}

def lift (w : ℝ → ℝ) (f : Ω → Plane → ℝ) (p : Ω × Point) :=
  f p.1 (p.2.1,p.2.2.1) * w p.2.2.2

def atom (w : ℝ → ℝ) (m : ℕ) (c : Node) (η : Ω → ℝ) :=
  lift w (fun ω => (tile m c).indicator (fun _ => η ω))

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem lift_pred {f : Ω → Plane → ℝ} (hv : PredictableField F (sample f)) (hw : Measurable w) :
    MarkedPredictable F (lift w f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => sample f z.1.1 z.1.2 z.2) := hv
  exact (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (hw.comp (measurable_snd.comp measurable_snd))

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem atom_pred (hc : 2 ≤ c.1) {η : Ω → ℝ} (hη : Measurable[F (start m c)] η)
    (hw : Measurable w) : MarkedPredictable F (atom w m c η) := by
  apply lift_pred _ hw
  rw [sample_eq hc]
  exact SpatialCell.predictable_field _ _ _ hη

/-- A bounded coefficient known on the support pulls out of the compensated
integral. The coefficient itself may depend on the sample. -/
theorem pull {f : Ω × Point → ℝ} (hi : Compensated D f I)
    {η : Ω → ℝ} {C : ℝ} (hb : ∀ ω, ‖η ω‖ ≤ C) {e : Ω × Point → ℝ}
    (hp : MarkedPredictable F e) (he : ∀ p, f p ≠ 0 → e p = η p.1) :
    Compensated D (fun z => η z.1 * f z) (fun t ω => η ω * I t ω) := by
  have eq {u : Ω × Point → ℝ} (hu : ∀ z, |u z| ≤ |f z|) :
      (fun z => η z.1 * u z) = (fun z => e z * u z) := by
    funext z
    by_cases hz : f z = 0
    · have hz' : u z = 0 := abs_nonpos_iff.mp (by simpa [hz] using hu z)
      simp [hz']
    · rw [he z hz]
  have hm : MarkedPredictable F (fun z => η z.1 * f z) := by
    rw [eq (fun _ => le_rfl)]
    exact Measurable.mul hp hi.predictable
  have hf : LocalCost ι P (fun z => η z.1 * f z) := by
    intro T
    filter_upwards [hi.localCost.mul C T] with ω hw
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hw
    have hl : ‖η ω * f (ω,p)‖ₑ ≤ ‖C * f (ω,p)‖ₑ := by
      rw [eNorm_mul,eNorm_mul,← ofReal_norm,← ofReal_norm C]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((hb _).trans (le_abs_self _))) le_rfl
    exact min_le_min (pow_le_pow_left₀ zero_le hl _) hl
  let u := trunc (exhaustion ι) Nat.cast f
  have hu : Approx ι F f u := canonical hi.predictable _
  let j := fun n z => η z.1 * u n z
  have hj : Approx ι F (fun z => η z.1 * f z) j := by
    constructor
    · intro n
      obtain ⟨B,hB⟩ := (hu.finite n).bounded
      obtain ⟨A,hA⟩ := (hu.finite n).support
      refine ⟨?_,⟨C*B,fun z => ?_⟩,⟨A,fun z hz => by simp [j,hA z hz]⟩⟩
      · change MarkedPredictable F (fun z => η z.1 * u n z)
        rw [eq (hu.dom n)]
        exact Measurable.mul hp (hu.finite n).pred
      · simp only [j,norm_mul]
        exact mul_le_mul (hb _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb z.1))
    · intro n z
      simp only [j,abs_mul]
      exact mul_le_mul_of_nonneg_left (hu.dom n z) (abs_nonneg _)
    · exact fun z => (hu.lim z).const_mul _
  apply IsIntegral.compensated _ hm hf
  apply (D.approx_iff hf hm hj _).mp
  intro T ε hε
  have hc : 0 < |C| + 1 := by positivity
  have ht := (D.canonical_iff f I).mpr hi.isIntegral T _ (div_pos hε hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t,ht',hh⟩
  have hd : D.value (j n) t ω = η ω * D.value (u n) t ω := by
    simp only [MarkedPRM.value,raw,j,integral_const_mul,mul_sub]
  rw [hd,← mul_sub,abs_mul] at hh
  refine ⟨t,ht',(div_lt_iff₀' hc).mpr (hh.trans_le ?_)⟩
  exact mul_le_mul_of_nonneg_right ((hb ω).trans ((le_abs_self C).trans
    (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)

theorem pull_cell (hc : 2 ≤ c.1) {η : Ω → ℝ} {C : ℝ} (hb : ∀ ω, ‖η ω‖ ≤ C)
    (hη : Measurable[F (start m c)] η)
    (hi : Compensated D (atom w m c (fun _ => 1)) I) :
    Compensated D (atom w m c η) (fun t ω => η ω * I t ω) := by
  have hs := atom_pred hc hη (measurable_const (a:=(1:ℝ)))
  have he (z : Ω × Point) (hz : atom w m c (fun _ => 1) z ≠ 0) :
      atom (fun _ => 1) m c η z = η z.1 := by
    by_cases hx : ((z.2.1:ℝ),z.2.2.1) ∈ tile m c
    · simp [atom,lift,hx]
    · exact False.elim (hz (by simp [atom,lift,hx]))
  convert pull hi hb hs he using 1
  funext z
  by_cases hx : ((z.2.1:ℝ),z.2.2.1) ∈ tile m c <;> simp [atom,lift,hx]

end SHEClosed.Actual.Limit
