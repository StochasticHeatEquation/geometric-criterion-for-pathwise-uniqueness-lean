import Actual.Horizon

open MeasureTheory Set Unified Unified.Mild Unified.Stable SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {a : Index} {γ : ℝ} {D : MarkedPRM a P F}

omit [F.IsRightContinuous] in
theorem initial_jump {g : Ω × Point → ℝ} {M : ℝ≥0 → Ω → ℝ}
    (j : Compensated D g M) : ∀ᵐ ω ∂P, M 0 ω = 0 := by
  obtain ⟨k,_,hk⟩ := ucp_subsequence
    (f:=fun n t ω => primitive a (D.N ω) (fun p => g (ω,p)) n t) (g:=M) (T:=0) (j.isIntegral 0)
  have hz := time_fibre_null a 0
  filter_upwards [hk,D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const) hz]
    with ω hw h0
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_) (abs_nonneg _)
  filter_upwards [hw] with n hn
  have he := hn 0 le_rfl
  have hs : (exhaustion a (k n)).carrier ∩ {p : Point | p.1 ≤ 0} ⊆
      {p : Point | p.1 = 0} := fun _ hp => le_antisymm hp.2 bot_le
  rw [primitive,setIntegral_measure_zero _ (measure_mono_null hs h0),
    setIntegral_measure_zero _ (measure_mono_null hs hz),sub_zero,zero_sub,abs_neg] at he
  exact he

theorem jump_blocks (h : Inputs P F a.val γ v)
    (I : Test → ℝ≥0 → Ω → ℝ) (hi : ∀ g, Good g → Compensated D (timeMarkField γ v g) (I g))
    (f : ℝ →ᵇ ℝ) (T : ℝ≥0) :
    ScalarBlocks P (fun g => I g T) f (fun ω t => I (fun z => f z.2) (min T t) ω) := by
  constructor
  · intro g k hg hk
    have ha := (hi g hg).add (hi k hk)
    have he : timeMarkField γ v g + timeMarkField γ v k = timeMarkField γ v (g+k) := by
      ext z
      simp [timeMarkField,add_mul]
    rw [he] at ha
    filter_upwards [(hi _ (hg.add hk)).unique ha] with ω hw
    exact hw T
  · intro g k B hm hb hg hl
    have hc : LocalCost a P (timeMarkField γ v (fun _ => B)) :=
      timeMarkField_localCost h.predictable h.nonneg (fun _ => le_rfl) h.finite
    refine Compensated.dominated (fun n => hi (g n) ⟨hm n,B,hb n⟩) (hi k hg) hc ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hs d
    have j : Compensated D (fun z => markField γ v f z.1 z.2) (I (fun z => f z.2)) :=
      hi _ (flat_good f)
    have jl := (j.block hs).mul d
    have he : (fun z => d*timeMarkField γ v (block s t f) z) =
        timeMarkField γ v (block s t (fun x => d*f x)) := by
      ext z
      by_cases hh : z.2.1 ∈ Ioc s t
      · simp only [timeMarkField,block,indicator_of_mem hh,mul_assoc]
      · simp [timeMarkField,block,hh]
    rw [he] at jl
    filter_upwards [(hi _ (block_good s t d f)).unique jl] with ω hw
    simpa only [min_comm t T,min_comm s T] using hw T

theorem jump_ramps (D : MarkedPRM a P F) (h : Inputs P F a.val γ v) :
    ∃ I : Test → ℝ≥0 → Ω → ℝ, (∀ g, Good g →
      Compensated D (timeMarkField γ v g) (I g) ∧ Adapted F (I g) ∧
        ∀ ω, IsCadlag (fun t => I g t ω)) ∧
      ∀ f : ℝ →ᵇ ℝ, TimeIBP P (fun ω t => I (fun z => f z.2) t.toNNReal ω)
        (rampAt (fun T g => I g T) f) := by
  classical
  have hex (g : Test) : ∃ M, Good g → Compensated D (timeMarkField γ v g) M ∧
      Adapted F M ∧ ∀ ω, IsCadlag (fun t => M t ω) := by
    by_cases hg : Good g
    · obtain ⟨hm,B,hb⟩ := hg
      obtain ⟨M,hM,ha,_,hc⟩ := (D.exists_compensated_iff
        (timeMarkField_predictable h.predictable γ hm)).mpr
          (timeMarkField_localCost h.predictable h.nonneg hb h.finite)
      exact ⟨M,fun _ => ⟨hM,ha,hc⟩⟩
    · exact ⟨0,fun hx => (hg hx).elim⟩
  choose I hi using hex
  refine ⟨I,hi,fun f => horizon_ibp _ _ f ?_ ?_ ?_⟩
  · exact ae_of_all _ (hi _ (flat_good f)).2.2
  · exact initial_jump (hi _ (flat_good f)).1
  · exact jump_blocks h I (fun g hg => (hi g hg).1) f

end SHEClosed.Actual
