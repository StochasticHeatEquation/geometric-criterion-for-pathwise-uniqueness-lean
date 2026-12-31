import Unified.Local17.HeatProbe

/-! A drift strictly outside the box suffices. Inside, use the actual first
moment bound and the explicit positive lower bound of J. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def radiusLimit (P : Kernel State State) (r : ℝ) :=
  Tendsto (fun n : ℕ => weightedNorm V ((act P)^[n] V) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r)

def height (P : Kernel State State) (l : ℝ) := weightedNorm V (resolvent P J l)

variable {P : Kernel State State} {M C η q r : ℝ}

theorem box_drift (sub : ∀ μ, P μ univ ≤ 1) (iy : ∀ μ, Integrable Y (P μ))
    (hm : 0 < M) (hq : 0 ≤ q) (hc : 0 < C) (he : η ∈ Ioo (0:ℝ) 1)
    (mean : ∀ μ, act P Y μ ≤ C * Z μ ^ (1-η) * Y μ ^ η)
    (off : ∀ μ ∉ box Y Z M, act P V μ ≤ q * V μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ,
      (∫⁻ ν, ENNReal.ofReal (V ν) ∂P μ) ≤ ENNReal.ofReal (q * V μ + B * J μ) := by
  let T := 1 + C * (Real.sqrt 128 * M) ^ (1-η) * M ^ η
  have tp : 0 < T := by unfold T; positivity
  obtain ⟨fp, lower⟩ := probe_box hm
  have iv : ∀ μ, Integrable V (P μ) :=
    integrable_weight my mz yp zn sub iy (p := 1/4) (by constructor <;> norm_num) 8
  have vp (μ) : 0 < V μ := weight_pos yp zn (1/4) 8 μ
  refine ⟨T / floorJ M, div_pos tp fp, fun μ => ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (iv μ) (ae_of_all _ fun ν => (vp ν).le)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : μ ∈ box Y Z M
  · have yy : act P Y μ ≤ C * (Real.sqrt 128 * M) ^ (1-η) * M ^ η :=
      (mean μ).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zn μ)
          ((narrow_le μ).trans (mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg _)))
          (sub_nonneg.mpr he.2.le)) hc.le)
        (Real.rpow_le_rpow (yp μ).le h.1 he.1.le)
        (Real.rpow_nonneg (yp μ).le _) (by positivity))
    have upper (ν) : V ν ≤ 1 + Y ν := by
      apply (weight_le yp zn (1/4) 8 ν).trans
      rcases le_total (Y ν) 1 with a|a
      · exact (Real.rpow_le_one (yp ν).le a (by norm_num : (0:ℝ) ≤ 1/4)).trans
          (le_add_of_nonneg_right (yp ν).le)
      · exact ((Real.rpow_le_rpow_of_exponent_le a (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)
    obtain ⟨i, e⟩ := subprob_const sub μ
    have u := integral_mono (iv μ) (i.add (iy μ)) upper
    simp only [Pi.add_apply] at u
    rw [integral_add i (iy μ)] at u
    have v : T ≤ T / floorJ M * J μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ fp]
      exact mul_le_mul_of_nonneg_left (lower μ h) tp.le
    exact (u.trans (add_le_add e yy)).trans (v.trans
      (le_add_of_nonneg_left (mul_nonneg hq (vp μ).le)))
  · exact (off μ h).trans (le_add_of_nonneg_right
      (mul_nonneg (div_pos tp fp).le (probe_bounds (zn μ)).1))

theorem box_sequence (sub : ∀ μ, P μ univ ≤ 1) (iy : ∀ μ, Integrable Y (P μ))
    (hm : 0 < M) (hq : 0 ≤ q) (hc : 0 < C) (he : η ∈ Ioo (0:ℝ) 1)
    (mean : ∀ μ, act P Y μ ≤ C * Z μ ^ (1-η) * Y μ ^ η)
    (off : ∀ μ ∉ box Y Z M, act P V μ ≤ q * V μ)
    (rad : radiusLimit P r) (hr : q < r) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 r) ∧ Tendsto (height P ∘ l) atTop atTop ∧
      ∀ n, admissibleSum P Y Z r (l n) (height P (l n)) (resolvent P J (l n)) := by
  let _ : Nonempty State := inhabited_state
  obtain ⟨B, bp, drift⟩ := box_drift sub iy hm hq hc he mean off
  obtain ⟨A, _, aj⟩ := probe_main
  let a := fun n : ℕ => r + 1 / ((n:ℝ)+1)
  have ha (n) : r < a n := lt_add_of_pos_right _ (by positivity)
  have ta : Tendsto a atTop (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have divg (n) := positive_resolvent_divergence
    (V := V) (J := J) (measurable_weight my mz (1/4) 8) (weight_pos yp zn (1/4) 8)
    (measurable_probe mz) (fun μ => (probe_bounds (zn μ)).1) aj hq bp drift rad hr (ha n)
  have td : Tendsto (height P ∘ a) atTop atTop :=
    norm_tendsto_atTop (hq.trans_lt hr) hr bp ha ta (fun n => (divg n).2.2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (td.eventually (eventually_ge_atTop 1))
  have sh : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  exact ⟨fun n => a (n+N), ta.comp sh, td.comp sh, fun n =>
    ⟨ha _, hN _ (Nat.le_add_left N n), (divg _).2.1, (divg _).1⟩⟩

end Unified.Local17.Physical
