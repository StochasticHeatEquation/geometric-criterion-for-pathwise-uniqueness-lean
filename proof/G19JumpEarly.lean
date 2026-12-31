import G19JumpBound

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.Theory10 Unified.Couple.Lip Unified.Conv Unified.Stable
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {R S T r t d : ℝ≥0} {K : Flow} {U : Set ℝ}
    {τ : Ω → WithTop ℝ≥0} {L : ℝ} {α : ℝ} {a : Stable.Index}
    {b u v f : Field Ω} {M N Z : ℝ≥0 → Ω → Conv.Space}

/-- Before r ≤ S ≤ T the two physical columns are identical as L² classes.
The time slice S itself is null here. It is kept in the scalar observation. -/
theorem past_atom (K : Flow) (hr : r ≤ S) (hS : S ≤ T) (s : ℝ≥0) (y : ℝ) :
    past r ((branch K).atom S s y) = past r ((branch K).atom T s y) := by
  by_cases hs : 0 < s
  · simp only [branch,if_pos hs]
    apply Lp.ext
    have hn : ∀ᵐ p ∂(volume : Measure Plane), p.1 ≠ (S:ℝ) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact Measure.quasiMeasurePreserving_fst.ae
        (show ∀ᵐ z ∂(volume : Measure ℝ), z ≠ (S:ℝ) by simp [ae_iff])
    filter_upwards [past_ae r (K.vector S (s,y)),past_ae r (K.vector T (s,y)),
      (K.column_mem S (s,y)).coeFn_toLp,(K.column_mem T (s,y)).coeFn_toLp,hn] with p h k e d he
    rw [h,k]
    by_cases hp : p ∈ Prod.fst ⁻¹' Iic (r:ℝ)
    · have hl : p.1 < S := lt_of_le_of_ne
        ((show p.1 ≤ r from hp).trans (NNReal.coe_le_coe.mpr hr)) he
      have ht : p.1 < T := hl.trans_le (NNReal.coe_le_coe.mpr hS)
      simp only [indicator_of_mem hp,Flow.vector,e,d,Flow.column,hl,ht]
    rw [indicator_of_notMem hp,indicator_of_notMem hp]
  simp [branch,hs]

theorem earlier (K : Flow) (hr : r ≤ S) (hS : S ≤ T) (x : Conv.Space)
    (b u : Field Ω) (s : ℝ≥0) (w : Ω) (y : ℝ) :
    inner ℝ (past r x) (Theory10.drive (branch K) S b u s w y) =
    inner ℝ (past r x) (Theory10.drive (branch K) T b u s w y) := by
  simp only [Theory10.drive]
  split
  · rw [real_inner_smul_right,real_inner_smul_right,past_inner,past_inner,past_atom K hr hS]
  exact rfl

theorem earlier_sub (K : Flow) (hr : r ≤ S) (hS : S ≤ T) (x : Conv.Space)
    (b u v : Field Ω) (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (w : Ω) (y : ℝ) :
    inner ℝ (past r x) (Theory10.drive (branch K) S b (stopField τ (u-v)) s w y) =
      if (s : WithTop ℝ≥0) ≤ τ w then
        inner ℝ (past r x) (Theory10.drive (branch K) T b u s w y) -
        inner ℝ (past r x) (Theory10.drive (branch K) T b v s w y) else 0 := by
  rw [earlier K hr hS]
  by_cases hs : 0 < s
  · by_cases h : (s : WithTop ℝ≥0) ≤ τ w
    · simp only [Theory10.drive,stopField,if_pos hs,if_pos (And.intro hs h),if_pos h,
        Pi.sub_apply,mul_sub,sub_smul,inner_sub_right]
    simp only [Theory10.drive,stopField,ite_eq_left hs,ite_eq_right (mt And.right h),ite_eq_right h,
      mul_zero,zero_smul,inner_zero_right]
  simp only [Theory10.drive,ite_eq_right hs,inner_zero_right,sub_self,ite_self]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

def Witness (D : MarkedPRM a P F) (K : Flow) (T : ℝ≥0) (b u : Field Ω)
    (M : ℝ≥0 → Ω → Conv.Space) :=
  ∃ (_ : Tail.Pred F (Theory10.drive (branch K) T b u))
    (_ : ∀ᵐ w ∂P, Tail.clock a.val 0 T (Theory10.drive (branch K) T b u) w ≠ ∞),
    Tail.Jump Conv.basis D (Theory10.drive (branch K) T b u) 0 T univ M

theorem stopped_projection
    (hm : Witness D K T b u M) (hn : Witness D K T b v N)
    (hτ : IsStoppingTime F τ) (hs : S ≤ T)
    (pr : Tail.Pred F (Theory10.drive (branch K) S b (stopField τ (u-v))))
    (fin : ∀ᵐ w ∂P, Tail.clock a.val 0 T
      (Theory10.drive (branch K) S b (stopField τ (u-v))) w ≠ ∞)
    (j : Tail.Jump Conv.basis D (Theory10.drive (branch K) S b (stopField τ (u-v))) 0 T univ Z) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ w →
      M T w p - N T w p = Z T w p := by
  obtain ⟨pm,fm,jm⟩ := hm
  obtain ⟨pn,fn',jn⟩ := hn
  refine Theory10.past_strip (S:=S) (X:=fun _ => M T) (Y:=fun _ => N T) (Z:=fun _ => Z T)
    (τ:=τ) ?_
  intro r hr x
  exact Couple.jump_before hτ pm pn pr fm fn' fin jm jn j (past r x)
    (earlier_sub K hr hs x b u v τ) (fun s w y h =>
      ⟨past_drive (branch K) x b u T r s w y h,past_drive (branch K) x b v T r s w y h⟩)

theorem shorter (h : S ≤ T) : Clock.spaceTime S ≤ Clock.spaceTime T := by
  rw [spaceTime_eq,spaceTime_eq]
  exact Measure.restrict_mono (preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))) le_rfl

theorem stopped_bound (hm : Witness D K T b u M) (hn : Witness D K T b v N)
    (hp : PredictableField F (u-v)) (e : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice (u-v) w p = M T w p - N T w p)
    (hτ : IsStoppingTime F τ) (hs : S ≤ T)
    (pr : Tail.Pred F (Theory10.drive (branch K) S b (stopField τ (u-v))))
    (fin : ∀ᵐ w ∂P, Tail.clock a.val 0 T
      (Theory10.drive (branch K) S b (stopField τ (u-v))) w ≠ ∞) :
    (∫⁻ w, cost τ (u-v) S w ∂P) ≤
      ENNReal.ofReal (Tail.stableConst (finiteConstant a).toReal a.val 1) *
      ∫⁻ w, Tail.clock a.val 0 T (Theory10.drive (branch K) S b (stopField τ (u-v))) w ^
        (1/a.val) ∂P := by
  obtain ⟨Z,j⟩ := Tail.jump_exists Conv.basis D pr MeasurableSet.univ fin
  have hz := stopped_projection hm hn hτ hs pr fin j
  have le : ∀ᵐ w ∂P, cost τ (u-v) S w ≤ Tail.maximum 0 T Z w := by
    filter_upwards [e,hz,j.zero] with w he h hs0
    calc
      _ ≤ eLpNorm (Z T w) 2 (Clock.spaceTime S) := by
        apply eLpNorm_mono_ae (slice_meas (show Tail.Pred F (stopField τ (u-v)) from
          hp.stopField hτ) w).aestronglyMeasurable
        filter_upwards [he.filter_mono (ae_mono (shorter hs)),h] with p hp' h'
        simp only [slice,stopField]
        split
        · next hpt => exact le_of_eq (congrArg norm (hp'.trans (h' hpt.2)))
        rw [norm_zero]
        exact norm_nonneg _
      _ ≤ ‖Z T w‖ₑ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_mono_measure _ (LinearInputs16.time_le S)
      _ ≤ Tail.maximum 0 T Z w := by
        refine le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
          ⟨T.val_nonneg,le_rfl⟩) ?_
        rw [Real.toNNReal_coe,hs0 0 le_rfl,sub_zero]
  refine (lintegral_mono_ae le).trans ?_
  simpa only [Measure.restrict_univ, ENNReal.rpow_one] using
    j.moment pr MeasurableSet.univ (G:=univ) MeasurableSet.univ (q:=1) le_rfl a.property.1

end SHEUnified.Group19.Killed.Full
end
