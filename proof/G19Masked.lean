import Unified.LinearUnique16.State

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped NNReal ENNReal Topology Unified.Conv

noncomputable section
namespace SHEUnified.Group19.Finite

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {b u v : ScalarField Ω} {L : ℝ} {A : Heat} {σ : Ω → ℝ≥0}

theorem unrestricted (T : ℝ≥0) : Group16Stop.strip T univ = Clock.spaceTime T := by
  rw [Unique.strip_eq MeasurableSet.univ,preimage_univ,Measure.restrict_univ]

theorem cut_common (B : Integral P F T) (hb : Multiplier F univ b L)
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ w ∂P, σ w ≤ T)
    (e : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice u w p - slice v w p =
        B.vector (drive A T b u) T w p - B.vector (drive A T b v) T w p) :
    Restricted P F T univ σ A 0 u v (B.vector (drive A T b (diffAt σ u v)) T) := by
  have hw := hu.stopped hv hs
  have past := rational_strip hT (projected B A hb hu hv hs)
  refine ⟨hw,?_⟩
  rw [unrestricted]
  filter_upwards [hw.mem,e,past] with w hm he h
  have eq : slice (diffAt σ u v) w =ᵐ[Clock.spaceTime T]
      masked σ A 0 (diffAt σ u v) (B.vector (drive A T b (diffAt σ u v)) T) w := by
    filter_upwards [he,h] with q hq hq'
    have d : slice (diffAt σ u v) w q =
        if q.1.toNNReal ≤ σ w then slice u w q - slice v w q else 0 := by
      simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,Pi.sub_apply]
    rw [d,masked]
    by_cases hqτ : q.1.toNNReal ≤ σ w
    · rw [ite_eq_left hqτ,ite_eq_left hqτ,hq,hq' hqτ]
      simp [Group16Stop.value,Group16Stop.drift,slice]
    · simp only [ite_eq_right hqτ]
  exact ⟨hm,hm.ae_eq eq,MemLp.toLp_congr _ _ eq⟩

/-- The common seed can have arbitrary dependence on the past. It cancels
before using the stopped estimate, so no moment of the initial mass is needed.
The finite-variance integral must be the actual one for both fields. -/
theorem arbitrary_seed [IsProbabilityMeasure P] [F.IsRightContinuous]
    (B : Integral P F T) (ha : ScalarAdapted B) (Q : Rows A)
    (hb : Multiplier F univ b L)
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    {seed : Ω → Plane → ℝ}
    (eu : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice u w p = seed w p + B.vector (drive A T b u) T w p)
    (ev : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice v w p = seed w p + B.vector (drive A T b v) T w p) :
    ∀ᵐ w ∂P, slice u w =ᵐ[Clock.spaceTime T] slice v w := by
  have e : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice u w p - slice v w p =
        B.vector (drive A T b u) T w p - B.vector (drive A T b v) T w p := by
    filter_upwards [eu,ev] with w a b'
    filter_upwards [a,b'] with p c d
    rw [c,d,add_sub_add_left_eq_sub]
  have hc : Multiplier F univ (0 : ScalarField Ω) 0 :=
    ⟨measurable_const,le_rfl,by intros; simp,by intros; rfl⟩
  let τ := fun _ : Ω => T
  have ht : ∀ᵐ w ∂P, τ w ≤ T := ae_of_all _ (fun _ => le_rfl)
  have hs : IsStoppingTime F (liftTime τ) := isStoppingTime_const F T
  have g := hu.sub hv
  have ez (n : ℕ) : ∀ᵐ w ∂P, slice (diffAt (Unique.cut τ (u-v) n) u v) w
      =ᵐ[Clock.spaceTime T] 0 := by
    have hs' := Unique.cut_stop hs g.pred n
    have ht' := ht.mono fun w hw => (Unique.cut_le τ (u-v) n w).trans hw
    have hr := cut_common B hb hu hv hs' ht' e
    have hz := Unique.restrict_zero B ha Q MeasurableSet.univ hb hc hr
      (fun _ hη => Unique.cut_bound τ n (hu.stopped hv hs').pred hη)
    rwa [unrestricted] at hz
  have htime : ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
    rw [spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    exact Real.toNNReal_le_iff_le_coe.mpr hp.2
  filter_upwards [ae_all_iff.mpr ez,Unique.cut_cover g ht] with w he hw
  obtain ⟨n,hn⟩ := hw
  filter_upwards [he n,htime] with p hp hpt
  change p.1.toNNReal ≤ τ w at hpt
  simp only [slice,diffAt,liftTime,hn,WithTop.coe_le_coe,ite_eq_left hpt,Pi.sub_apply,
    Pi.zero_apply,sub_eq_zero] at hp
  exact hp

end SHEUnified.Group19.Finite
end

