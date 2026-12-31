import Actual.Reaction
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}

theorem q_good (p : Scheme) (hh : Measurable (Function.uncurry h)) (n : ℕ) :
    Good p (q p h n) := by
  induction n with
  | zero => exact ⟨measurable_const, fun _ ht => by
      intro x
      exact ⟨le_rfl,mul_nonneg p.Mnonneg ht.le⟩⟩
  | succ n ih =>
    refine ⟨?_,fun t ht x => ⟨?_,damp_linear p.Cpos (source_strip hh ih)
      (fun _ hr y => (source_bounds h ih hr y).2) ht x⟩⟩
    · have hm := q_meas p (U:=fun _ : Unit => h) (hh.comp measurable_snd) (n+1)
      exact hm.comp (f:=fun z => ((),z)) (measurable_const.prodMk measurable_id)
    · apply setIntegral_nonneg measurableSet_Ioo
      intro r hr
      exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y =>
        mul_nonneg (heatKernel_nonneg _ _) (source_bounds h ih hr.1 y).1)

theorem gain_le (p : Scheme) {x a b : ℝ} (hab : a ≤ b) :
    p.c * cutoff p.A p.n p.ξ p.γ x b - p.c * cutoff p.A p.n p.ξ p.γ x a ≤ p.C*(b-a) := by
  have hd := (gain_increment p.A x p.radius p.shift p.power.1 p.power.2 p.drift
    (show p.c * (p.γ * p.ξ ^ (p.γ-1)) ≤ p.C from le_add_of_nonneg_left zero_le_one) hab).1
  unfold gain at hd
  linarith

theorem q_increasing (p : Scheme) (hh : Measurable (Function.uncurry h)) (ht : 0 < t) (x : ℝ) :
    Monotone fun n => q p h n t x := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing t x with
  | zero => exact ((q_good p hh 1).2 t ht x).1
  | succ n ih =>
    refine damp_mono p.Cpos.le (source_strip hh (q_good p hh n))
      (source_strip hh (q_good p hh (n+1))) ?_ t x
    intro r hr y
    have he := gain_le p (x:=y) (sub_le_sub_left (ih hr y) (h r y))
    unfold src react
    linarith

theorem q_lim (p : Scheme) (hh : Measurable (Function.uncurry h)) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n => q p h n t x) atTop (𝓝 (correction p h t x)) :=
  tendsto_atTop_ciSup (q_increasing p hh ht x)
    ⟨p.M*t,forall_mem_range.mpr fun n => ((q_good p hh n).2 t ht x).2⟩

theorem q_final (p : Scheme) (hh : Measurable (Function.uncurry h)) :
    Good p (correction p h) :=
  ⟨Measurable.iSup (f:=fun n (z : ℝ × ℝ) => q p h n z.1 z.2) (fun n => (q_good p hh n).1),
    fun t ht x => isClosed_Icc.mem_of_tendsto (q_lim p hh ht x)
      (.of_forall fun n => (q_good p hh n).2 t ht x)⟩

theorem q_fixed (p : Scheme) (hh : Measurable (Function.uncurry h)) (ht : 0 < t) (x : ℝ) :
    correction p h t x = damp p.C (src p h (correction p h)) t x := by
  apply tendsto_nhds_unique ((q_lim p hh ht x).comp (tendsto_add_atTop_nat 1))
  refine damp_limit p.Cpos.le (fun n => source_strip hh (q_good p hh n))
    (B:=p.C*(p.M*t)+p.M) (fun n _ hr => source_bound h (q_good p hh n) hr) ?_ x
  intro r hr y
  have hc : Continuous (fun s => cutoff p.A p.n p.ξ p.γ y (h r y - s)) := by
    by_cases hy : y ∈ Icc (-p.n) p.n ∩ p.A
    · simp only [cutoff,indicator_of_mem hy]
      exact ((Real.continuous_rpow_const p.power.1).comp
        (by fun_prop : Continuous (fun s => min (max 0 (h r y - s)) p.n + p.ξ))).sub
        continuous_const
    simp only [cutoff,indicator_of_notMem hy]
    exact continuous_const
  have hl := q_lim p hh hr y
  exact (hl.const_mul p.C).add (((hc.tendsto _).comp hl).const_mul p.c)

theorem driven_eq (p : Scheme) (hh : Measurable (Function.uncurry h)) (ht : 0 < t) (x : ℝ) :
    solve p h t x = h t x -
      p.c * loss (fun r y => cutoff p.A p.n p.ξ p.γ y (solve p h r y)) t x := by
  have hg := q_final p hh
  have hu : Strip (correction p h) := by
    refine ⟨hg.1, fun T => ⟨p.M*T, fun r hr y => ?_⟩⟩
    have hq := hg.2 r hr.1 y
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2.trans (mul_le_mul_of_nonneg_left hr.2.le p.Mnonneg)
  have hv : Strip (react p h (correction p h)) := by
    refine ⟨reaction_meas p hh hg.1,fun _ => ⟨p.n^p.γ,fun r _ y => ?_⟩⟩
    have hq := rc p h (correction p h) r y
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  have he := (source_strip hh hg).duhamel p.Cpos ht x
  have hs : loss (damp p.C (src p h (correction p h))) t x = loss (correction p h) t x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    unfold smoothed
    simp_rw [q_fixed p hh hr.1]
  rw [hs,← q_fixed p hh ht x] at he
  have hm := loss_combo hu hv p.C p.c t x
  change loss (src p h (correction p h)) t x = _ at hm
  rw [hm] at he
  change h t x - correction p h t x = h t x - p.c * loss (react p h (correction p h)) t x
  linarith

end SHEClosed.Actual.Driven
