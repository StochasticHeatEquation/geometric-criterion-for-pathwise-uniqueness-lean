import Unified.DotTakeover.OrdinaryWindowSubcriticalRoot
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local17
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowSpectral
open Unified.Local17.Physical
set_option maxHeartbeats 1400000

/-- Any strict subcritical exponent is controlled by the true spectral
radius limit and the original compact-scale V bound. This is weaker
than the exact-radius spectral theorem, and suffices for the original
ordinary-window sigma after choosing sigma<eta<rho. -/
theorem subcritical_V_bound {K : Law} {k b C ρ η : ℝ}
    (hb : b∈Ioo (0:ℝ) 1) (hC : 0≤C) (hη : 0<η) (hηρ : η<ρ)
    (ini : ∀ μ, K 0 μ=Measure.dirac μ)
    (law : ∀ s∈Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (sem : scaleLaw K k)
    (win : ∀ s∈Icc b 1, ∀ μ, readQ K focus k s wide μ≤C*wide μ)
    (rad : radiusLimit (transition K k b) (b^ρ)) :
    ∃ A : ℝ, 0≤A ∧ ∀ q∈Ioc (0:ℝ) 1, ∀ μ, readQ K focus k q wide μ≤A*q^η*wide μ := by
  let P := transition K k b
  have mV : Measurable V := measurable_weight my mz (1/4) 8
  have hV (μ : State) : 0<V μ := weight_pos yp zn (1/4) 8 μ
  have iV (μ : State) : Integrable V (P μ) := by
    have iF := wide_integrable hb.1 μ.val (law b ⟨hb.1,hb.2.le⟩ μ.val) k
    rw [← restore_V] at iF
    have hkill : (P μ).map Subtype.val=(full K k b μ.val).restrict {s | s≠(0:FM)} := by
      rw [full,Kernel.map_apply _ (focus_meas _ _ _)]
      exact killed K k b μ
    have himap : Integrable (restoreZero 0 V) ((P μ).map Subtype.val) := by
      rw [hkill]; exact iF.integrableOn
    have h := (integrable_map_measure (restore_meas mV).aestronglyMeasurable measurable_subtypeVal.aemeasurable).mp himap
    simpa only [Function.comp_def,restoreZero_val] using h
  have hPV (μ : State) : act P V μ≤C*V μ := by
    have h := win b ⟨le_rfl,hb.2.le⟩ μ.val
    rw [← restore_V,read_act mV,restoreZero_val] at h
    exact h
  let W := fun n : ℕ => weightedNorm V ((act P)^[n] V)
  have it (n : ℕ) := iterate_bound mV (fun μ => (hV μ).le) (fun μ => le_rfl) iV hC hPV n
  have hbd (n : ℕ) : BddAbove (range fun μ => |(act P)^[n] V μ|/V μ) := by
    refine ⟨C^n,?_⟩
    rintro x ⟨μ,rfl⟩
    change |(act P)^[n] V μ|/V μ ≤ C^n
    rw [abs_of_nonneg ((it n).2 μ).1.1]
    exact (div_le_iff₀ (hV μ)).mpr ((it n).2 μ).1.2
  have hrel (n : ℕ) (μ : State) : (act P)^[n] V μ≤W n*V μ := by
    have h := le_ciSup (hbd n) μ
    rw [abs_of_nonneg ((it n).2 μ).1.1] at h
    exact (div_le_iff₀ (hV μ)).mp h
  have hW (n : ℕ) : 0≤W n := by
    let μ := Classical.choice inhabited_state
    exact (div_nonneg (abs_nonneg _) (hV μ).le).trans (le_ciSup (hbd n) μ)
  obtain ⟨B,hB,hpower⟩ := root_limit_uniform_upper hW (Real.rpow_pos_of_pos hb.1 η)
    (Real.rpow_lt_rpow_of_exponent_gt hb.1 hb.2 hηρ) rad
  have hB0 : 0≤B := by linarith
  have hwp (n : ℕ) (μ : FM) : readQ K focus k (b^n) wide μ≤B*(b^η)^n*wide μ := by
    have he : readQ K focus k (b^n) wide = restoreZero 0 ((act P)^[n] V) := by
      rw [← wide_powers hb ini law sem n,← restore_V,full_iterate hb.1 (law b ⟨hb.1,hb.2.le⟩ 0)]
    rw [he,← restore_V]
    by_cases hz : μ=0
    · rw [hz,restoreZero_zero,restoreZero_zero,mul_zero]
    · let x : State := ⟨μ,hz⟩
      change restoreZero 0 ((act P)^[n] V) x.val≤B*(b^η)^n*restoreZero 0 V x.val
      rw [restoreZero_val,restoreZero_val]
      exact (hrel n x).trans (mul_le_mul_of_nonneg_right (hpower n) (hV x).le)
  let A := C*B*b^(-η)
  have hA : 0≤A := mul_nonneg (mul_nonneg hC hB0) (Real.rpow_nonneg hb.1.le _)
  have mw : Measurable wide := by rw [← restore_V]; exact restore_meas mV
  have hwn : ∀ μ, 0≤wide μ := by
    intro μ
    rw [← restore_V]
    by_cases hz : μ=0
    · rw [hz,restoreZero_zero]
    · let x : State := ⟨μ,hz⟩
      change 0≤restoreZero 0 V x.val
      rw [restoreZero_val]
      exact (hV x).le
  refine ⟨A,hA,?_⟩
  intro q hq μ
  obtain ⟨n,hl,hh⟩ := exists_nat_pow_near_of_lt_one hq.1 hq.2 hb.1 hb.2
  let s := q/b^n
  have hn : 0<b^n := pow_pos hb.1 n
  have hsc : s∈Icc b 1 := ⟨(le_div_iff₀ hn).mpr (by rw [mul_comm,pow_succ] at *; exact hl.le),(div_le_one hn).mpr hh⟩
  have hs : s∈Ioc (0:ℝ) 1 := ⟨hb.1.trans_le hsc.1,hsc.2⟩
  have hnn : b^n∈Ioc (0:ℝ) 1 := ⟨hn,pow_le_one₀ hb.1.le hb.2.le⟩
  have hsq : b^n*s=q := by dsimp [s]; field_simp
  have hcomp : full K k s ∘ₖ full K k (b^n) = full K k q := by rw [sem _ hnn _ hs,hsq]
  have hi : Integrable wide ((full K k s ∘ₖ full K k (b^n)) μ) := by
    rw [hcomp]; exact wide_integrable hq.1 μ (law q hq μ) k
  have hin : Integrable wide (full K k (b^n) μ) := wide_integrable hn μ (law _ hnn μ) k
  have hread : readQ K focus k q wide μ ≤ C * readQ K focus k (b^n) wide μ := by
    calc
      _ = ∫ x, readQ K focus k s wide x ∂full K k (b^n) μ := by
        rw [← full_read mw,act,← hcomp,Kernel.integral_comp hi]
        exact integral_congr_ae (Eventually.of_forall fun x => full_read mw s x)
      _ ≤ ∫ x, C*wide x ∂full K k (b^n) μ := integral_mono_of_nonneg
        (Eventually.of_forall fun x => integral_nonneg fun y => hwn (focus s k 0 y)) (hin.const_mul C)
        (Eventually.of_forall fun x => win s hsc x)
      _ = _ := by rw [integral_const_mul,← full_read mw]; rfl
  have hηpow : (b^η)^n≤b^(-η)*q^η := by
    have hh' := Real.rpow_le_rpow (pow_nonneg hb.1.le (n+1)) hl.le hη.le
    rw [pow_succ,Real.mul_rpow (pow_nonneg hb.1.le _) hb.1.le] at hh'
    have hbp := Real.rpow_pos_of_pos hb.1 η
    have h := (le_div_iff₀ hbp).mpr hh'
    calc
      (b^η)^n = (b^η)^(n:ℝ) := (Real.rpow_natCast _ _).symm
      _ = b^(η*(n:ℝ)) := (Real.rpow_mul hb.1.le _ _).symm
      _ = b^((n:ℝ)*η) := by rw [mul_comm]
      _ = (b^(n:ℝ))^η := Real.rpow_mul hb.1.le _ _
      _ = (b^n)^η := by rw [Real.rpow_natCast]
      _ ≤ q^η / b^η := h
      _ = _ := by rw [Real.rpow_neg hb.1.le,div_eq_mul_inv,mul_comm]
  refine hread.trans ?_
  calc
    _ ≤ C*(B*(b^η)^n*wide μ) := mul_le_mul_of_nonneg_left (hwp n μ) hC
    _ = (C*B)*(b^η)^n*wide μ := by ring
    _ ≤ (C*B)*(b^(-η)*q^η)*wide μ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hηpow (mul_nonneg hC hB0)) (hwn μ)
    _ = _ := by dsimp [A]; ring
end Unified.DotTakeover.OrdinaryWindowSpectral
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.subcritical_V_bound

