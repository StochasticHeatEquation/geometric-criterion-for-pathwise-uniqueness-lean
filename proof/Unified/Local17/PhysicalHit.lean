import Unified.Local17.PhysicalHalf
import Unified.Local17.PhysicalRadius
import Unified.Local17.RadiusHit

/-! Pass the hit-event lower bound to the radius of the killed operator.
All iterates in the event estimate refer to the full zoomed process. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b M q : ℝ}

theorem full_restored {f : State → ℝ} (hb : 0 < b) (hz : heatRead K b 0)
    (mf : Measurable f) (k : ℝ) :
    act (full K k b) (restoreZero 0 f) = restoreZero 0 (act (transition K k b) f) := by
  funext μ
  rw [full_read (restore_meas mf)]
  by_cases z : μ = 0
  · rw [z, restoreZero_zero, readQ]
    apply integral_eq_zero_of_ae
    filter_upwards [zero_ae hb hz] with ν e
    simp [e]
  · let x : State := ⟨μ,z⟩
    change readQ K focus k b (restoreZero 0 f) x.val =
      restoreZero 0 (act (transition K k b) f) x.val
    rw [read_act mf, restoreZero_val]

theorem full_iterate (hb : 0 < b) (hz : heatRead K b 0) (k : ℝ) (n : ℕ) :
    (act (full K k b))^[n] (restoreZero 0 V) =
      restoreZero 0 ((act (transition K k b))^[n] V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact full_restored hb hz (measurable_iterate (measurable_weight my mz (1/4) 8) n) k

theorem full_growth (hb : 0 < b) (hz : heatRead K b 0) (k : ℝ) (n : ℕ) :
    nonzeroNorm 0 (restoreZero 0 V) ((act (full K k b))^[n] (restoreZero 0 V)) =
      growth (transition K k b) n := by
  rw [full_iterate hb hz, nonzeroNorm, growth, weightedNorm]
  apply iSup_congr
  intro μ
  rw [restoreZero_val, restoreZero_val,
    abs_of_nonneg (iterate_nonneg (P := transition K k b) (J := V)
      (fun x => (weight_pos yp zn (1/4) 8 x).le) n μ)]

theorem restored_integrable {f : State → ℝ} (hb : 0 < b) (hz : heatRead K b 0)
    (mf : Measurable f) (i : ∀ μ, Integrable f (transition K k b μ)) (μ : FM) :
    Integrable (restoreZero 0 f) (full K k b μ) := by
  have m := restore_meas mf
  rw [full,Kernel.map_apply _ (focus_meas _ _ _)]
  by_cases z : μ = 0
  · rw [z]
    apply (integrable_map_measure m.aestronglyMeasurable (focus_meas _ _ _).aemeasurable).mpr
    apply (integrable_zero _ _ _).congr
    filter_upwards [zero_ae hb hz] with ν e
    simp [e]
  · let x : State := ⟨μ,z⟩
    have j : Integrable (restoreZero 0 f) ((transition K k b x).map Subtype.val) := by
      apply (integrable_map_measure m.aestronglyMeasurable measurable_subtypeVal.aemeasurable).mpr
      simp only [Function.comp_def,restoreZero_val]
      exact i x
    rw [killed K k b x] at j
    have a := (integrable_indicator_iff nonzero_meas).mpr j
    have e : {ν : FM | ν ≠ 0}.indicator (restoreZero 0 f) = restoreZero 0 f := by
      funext ν
      by_cases t : ν = 0
      · simp [t]
      · exact indicator_of_mem t _
    rw [e] at a
    exact a

theorem physical_hit (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : 0 ≤ q)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ)
    {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (hit : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ C * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤
      C * (act (full K k b))^[n] (restoreZero 0 V) (x n i))
    (weights : ∀ n i, restoreZero 0 V (x n i) ≤ D) :
    b ^ (1/2 : ℝ) ≤ radius (transition K k b) := by
  let _ : Nonempty State := inhabited_state
  obtain ⟨iv,B,_,step⟩ := drift_step hb law hm hq off
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  have hp (μ : FM) (h : μ ≠ 0) : 0 < restoreZero 0 V μ :=
    (weight_pos yp zn (1/4) 8 ⟨μ,h⟩).trans_eq (restoreZero_val V ⟨μ,h⟩).symm
  have nn (μ) : 0 ≤ restoreZero 0 V μ := by
    by_cases h : μ = 0
    · simp [h]
    exact (hp μ h).le
  have pv (μ) : (∫⁻ ν, ENNReal.ofReal (restoreZero 0 V ν) ∂full K k b μ) ≤
      ENNReal.ofReal (max C B * restoreZero 0 V μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (restored_integrable hb.1 (law 0) mv iv μ)
      (ae_of_all _ nn)]
    apply ENNReal.ofReal_le_ofReal
    change act (full K k b) (restoreZero 0 V) μ ≤ _
    rw [full_restored hb.1 (law 0) mv]
    by_cases h : μ = 0
    · simp [h]
    let y : State := ⟨μ,h⟩
    change restoreZero 0 (act (transition K k b) V) y.val ≤ max C B * restoreZero 0 V y.val
    rw [restoreZero_val,restoreZero_val]
    exact (step y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos yp zn (1/4) 8 y).le)
  refine radius_hit_of_limit (x := x) (A := A) (restore_meas mv) (restoreZero_zero V) hp
    (hc.trans_le (le_max_left C B)) hd hb pv ?_ hit cover ?_ ?_ weights
  · simp_rw [full_growth hb.1 (law 0)]
    exact radius_limit hb law hm hq off
  · exact fun n => (num n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hb.1.le _)) _))
  · exact fun n i => (events n i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (iterate_nonneg nn _ _))

end Unified.Local17.Physical
