import L43L08.RawStable
import Unified.CoupleOrder

/-! Linearize the *unmasked*, untruncated difference. Unlike a direct
subtraction in nonnegative reals this does not presuppose the order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace DotCM.Order43
open Unified Unified.Stable Unified.Theory10 Unified.Couple.Lip
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Theory11 Unified.Theory11.BandClosure Unified.Theory11.Restart43
open SHEUnified.R2
open Unified.Local16.Strong (Fixed amplitude_lip)
open SHEClosed.Actual (amplitude amplitude_pred)
set_option maxHeartbeats 1900000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F} {n : ℕ} {T : ℝ≥0}
    {γ : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {M N : ℝ≥0 → Ω → Conv.Space}

variable {α₀ : ℝ}

def sec (a : Fixed α₀) (γ : ℝ) (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  diff (amplitude a.scheme γ v) (amplitude a.scheme γ u) t ω y / diff v u t ω y

omit m in
theorem sec_eq (a : Fixed α₀) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    sec a γ u v t ω y * diff v u t ω y =
      diff (amplitude a.scheme γ v) (amplitude a.scheme γ u) t ω y := by
  have h := amplitude_lip (u := v) (v := u) a hg hl t ω y
  change |diff (amplitude a.scheme γ v) (amplitude a.scheme γ u) t ω y| ≤
    a.lip γ * |diff v u t ω y| at h
  unfold sec
  by_cases e : diff v u t ω y = 0
  · rw [e,abs_zero,mul_zero,abs_nonpos_iff] at h
    rw [h,zero_div,zero_mul]
  exact div_mul_cancel₀ _ e

omit m in
theorem amp_mono (a : Fixed α₀) (hg : 0 ≤ γ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) (h : u t ω y ≤ v t ω y) :
    amplitude a.scheme γ u t ω y ≤ amplitude a.scheme γ v t ω y := by
  by_cases hy : y ∈ a.A
  · simp only [Fixed.scheme,amplitude,hy,ite_true]
    exact Real.toNNReal_mono (sub_le_sub
      (Real.rpow_le_rpow (add_nonneg (NNReal.coe_nonneg _) a.pos.le)
        (add_le_add (NNReal.coe_le_coe.mpr h) le_rfl) hg) le_rfl)
  simp [Fixed.scheme,amplitude,hy]

omit m in
theorem sec_bounds (a : Fixed α₀) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (u v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    0 ≤ sec a γ u v t ω y ∧ sec a γ u v t ω y ≤ a.lip γ ∧
      (y ∉ a.A → sec a γ u v t ω y = 0) := by
  constructor
  · rcases le_total (u t ω y) (v t ω y) with h|h
    · exact div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (amp_mono a hg t ω y h)))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (amp_mono a hg t ω y h)))
      (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))
  constructor
  · apply le_trans (le_abs_self _)
    rw [sec,abs_div]
    by_cases h : diff v u t ω y = 0
    · rw [h,abs_zero,div_zero]
      exact mul_nonneg hg (Real.rpow_nonneg a.pos.le _)
    exact (div_le_iff₀ (abs_pos.mpr h)).mpr (amplitude_lip (u := v) (v := u) a hg hl t ω y)
  intro hn
  simp [sec,diff,Fixed.scheme,amplitude,hn]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem sec_pred (a : Fixed α₀) (γ : ℝ)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    PredictableField F (sec a γ u v) := by
  exact Measurable.div
    (Measurable.sub (amplitude_pred a.scheme γ hv).coe_nnreal_real
      (amplitude_pred a.scheme γ hu).coe_nnreal_real)
    (Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real)

theorem marked_sub (a : Fixed α.val) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (ju : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude a.scheme γ u)) 0 T univ N)
    (jv : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude a.scheme γ v)) 0 T univ M) :
    Tail.Jump Conv.basis D (drive (stableHeat none) T (sec a γ u v) (diff v u))
      0 T univ (fun s ω => M s ω - N s ω) := by
  refine ⟨jv.1.sub ju.1,fun ω => (jv.2.1 ω).sub (ju.2.1 ω),fun i => ?_⟩
  have h := (jv.2.2 i).sub (ju.2.2 i)
  convert h using 1
  · funext z
    by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
    · have hp : 0 < z.2.1 := hz.2.1
      simp only [markedSlice,Pi.sub_apply,indicator_of_mem hz,Tail.component,
        drive,ite_eq_left hp,sec_eq a hg hl,Conv.integrand,Real.rpow_one]
      simp only [diff,sub_smul,inner_sub_right,sub_mul]
      <;> rfl
    simp only [markedSlice,Pi.sub_apply,indicator_of_notMem hz,sub_self]
  funext s ω
  simp only [Pi.sub_apply,inner_sub_right]

theorem marked_pair (D : MarkedPRM α P F) (a : Fixed α.val) (B : Inserts F n)
    (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (ju : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude a.scheme γ u)) 0 T univ N)
    (jv : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude a.scheme γ v)) 0 T univ M)
    (I : Ω → ℝ × ℝ → ℝ)
    (lo : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      (u p.1.toNNReal ω p.2 : ℝ) = I ω p + N T ω p)
    (hi : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      (v p.1.toNNReal ω p.2 : ℝ) = I ω p +
        givenField (T := T) none (fun _ => 0) (.inserted .empty B) ω p + M T ω p) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2) ∧
    (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T → u p.1 ω p.2.1 ≤ v p.1 ω p.2.1) := by
  have e : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice (diff v u) ω p =
      givenField (T := T) none (fun _ => 0) (.inserted .empty B) ω p +
        (M T ω - N T ω : Conv.Space) p := by
    filter_upwards [lo,hi] with ω h k
    filter_upwards [h,k,(Lp.coeFn_sub (M T ω) (N T ω)).filter_mono
      (ae_mono (time_dominated T))] with p l r d
    simp only [slice,diff,d,Pi.sub_apply,l,r]
    ring
  obtain ⟨fields,marks⟩ := stable_raw D B a.interval.measurableSet (a.bounded α.property.2)
    (sec_pred a γ hu hv) (mul_nonneg hg (Real.rpow_nonneg a.pos.le _))
    (sec_bounds a hg hl u v) (diff_pred hv hu) (marked_sub a hg hl ju jv) e
  exact ⟨fields.mono fun _ h => h.mono fun _ k => NNReal.coe_le_coe.mp (sub_nonneg.mp k),
    marks.mono fun _ h p hn ht => NNReal.coe_le_coe.mp (sub_nonneg.mp (h p hn ht))⟩

end DotCM.Order43
