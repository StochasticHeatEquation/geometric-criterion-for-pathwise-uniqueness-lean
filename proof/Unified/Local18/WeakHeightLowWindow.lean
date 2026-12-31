import Unified.Local18.WeakHeightLowRead
import Unified.Local18.WeakHeightLowScaled
import ScaledProbe
import KernelMean

/-! Conditional low heights on each deterministic physical window, from
the exact transition identity at its left endpoint and the same unit law. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ C H : ℝ} {μ : FM}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law}

theorem actual_height_window (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (hg : 0 ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C) (hH : 0 ≤ H)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C)
    : ∃ A : ℝ, 0 < A ∧ ∀ {S : Type v} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} {ν : FM} {Y : Paths.Process S} {v : Paths.Field S},
      Paths.PathData Q G α ν Y v → (∀ t, Shift.Transition Q G Y t (K t)) →
      ∀ h s x : ℝ, 0 < h → 400*h < s →
      ∀ᵐ z ∂slab, ∀ᵐ w ∂Q,
      Q[{w | zoomHeight v h (powerIndex α γ) s x w z ≤ H}.indicator (fun _ => (1:ℝ)) |
          G (s-400*h).toNNReal] w ≤
        A*(1+(∫ y, heatKernel (400+z.1) (z.2-y)
          ∂(startState Y (powerIndex α γ) h s x w : Measure ℝ)))^(-10*α) := by
  let k := powerIndex α γ
  obtain ⟨A,pA,bd⟩ := actual_window_cap actual ha hg hg' hc hH bands
  refine ⟨A,pA,?_⟩
  intro Ω m P prob F μ X u path tr h s x hh hs
  have ps : 0 < s := lt_trans (by positivity) hs
  have read := weak_height_read_on_slab_prod path ps hh k x
  have ha' : 0 ≤ s-400*h := sub_nonneg.mpr hs.le
  filter_upwards [read, (Measure.quasiMeasurePreserving_fst
    (ν := (volume : Measure ℝ))).ae (show ∀ᵐ r ∂slabTime, r ∈ Icc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Icc)] with z ry hr
  rcases z with ⟨r,y⟩
  let D := 400+r
  let d := h*D
  let c := x+Real.sqrt h*y
  let a := s-400*h
  have pD : 0 < D := by unfold D; linarith [hr.1]
  have pd : 0 < d := mul_pos hh pD
  have te : a+d = s+h*r := by unfold a d D; ring
  let T := (s+h*r).toNNReal
  have pT : 0 < T := Real.toNNReal_pos.mpr (by linarith [mul_nonneg hh.le hr.1])
  obtain ⟨f,_,hf⟩ := path.fixed T pT
  have reg : ∀ᵐ w ∂P, X T w ∈ Shift.regularMeasures := hf.mono fun w hw => ⟨f w,hw⟩
  let J (η : FM) := capRead k D H (Local17.Physical.focus d k c η)
  have mj : Measurable J := (capRead_meas k D H).comp (focus_meas d k c)
  have ij : Integrable (fun w => J (X (a+d).toNNReal w)) P := by
    refine (integrable_const (1:ℝ)).mono' (mj.comp path.adapted.measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => (Real.norm_of_nonneg (capRead_range k D H _).1).trans_le
      (capRead_range k D H _).2
  have eq : {w | zoomHeight u h k s x w (r,y) ≤ H}.indicator (fun _ => (1:ℝ))
      =ᵐ[P] fun w => J (X (a+d).toNNReal w) := by
    filter_upwards [ry,reg] with w hw rw
    have e := CriticalGeometry.zoomValue pd k c rw 0
    change (readProfile (Local17.Physical.focus d k c (X T w)) 0 : ℝ) =
      d^(-k) * (readProfile (X T w) (0*Real.sqrt d+c) : ℝ) at e
    rw [zero_mul,zero_add] at e
    have dy : d^(-k) = h^(-k)*D^(-k) := Real.mul_rpow hh.le pD.le
    have e' : (readProfile (Local17.Physical.focus d k c (X T w)) 0 : ℝ) =
        D^(-k)*zoomHeight u h k s x w (r,y) := by
      rw [e,dy,hw]
      change (h^(-k)*D^(-k))*(readProfile (X T w) c : ℝ) =
        D^(-k)*(h^(-k)*(readProfile (X T w) c : ℝ))
      ring
    have iff : (readProfile (Local17.Physical.focus d k c (X T w)) 0 : ℝ) ≤ D^(-k)*H ↔
        zoomHeight u h k s x w (r,y) ≤ H := by
      rw [e',mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos pD _)]
    rw [te]
    change _ = capRead k D H (Local17.Physical.focus d k c (X T w))
    by_cases hcap : zoomHeight u h k s x w (r,y) ≤ H
    · rw [indicator_of_mem hcap]
      simp [capRead,iff.mpr hcap]
    · rw [indicator_of_notMem hcap]
      have hn : ¬ (readProfile (Local17.Physical.focus d k c (X T w)) 0 : ℝ) ≤ D^(-k)*H :=
        fun hp => hcap (iff.mp hp)
      simp [capRead,hn]
  have proj := futureProjection path.adapted ha' pd.le (tr _) mj ij
  have dec : ∀ᵐ w ∂P,
      P[{w | zoomHeight u h k s x w (r,y) ≤ H}.indicator (fun _ => (1:ℝ)) |
        F a.toNNReal] w ≤
        A*(1+(∫ y', heatKernel D (y-y')
          ∂(startState X k h s x w : Measure ℝ)))^(-10*α) := by
    filter_upwards [condExp_congr_ae (m := F a.toNNReal) eq,proj] with w ew ep
    rw [ew,ep]
    exact bd (X a.toNNReal w) h D x y hh (by unfold D; constructor <;> linarith [hr.1,hr.2])
  exact dec

end Unified.Local18

#print axioms Unified.Local18.actual_height_window
