import Unified.Theory07.Residual

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s M : ℝ} {h : ℝ → ℝ}

/-- A uniform modulus survives centering. -/
theorem potential_increment (hl : 0 < ℓ) (hh : Density h) (x z : ℝ) :
    potential ℓ h x - potential ℓ h z ≤ ℓ * |x-z| := by
  have hk (y : ℝ) : kernel ℓ x y - kernel ℓ z y ≤ ℓ * |x-z| := by
    have he : exp (-ℓ * |x-z|) * kernel ℓ x y ≤ kernel ℓ z y := by
      unfold kernel
      rw [← exp_add, exp_le_exp]
      have hi : |z-y| ≤ |x-z| + |x-y| := by
        simpa [abs_sub_comm z x] using abs_add_le (z-x) (x-y)
      nlinarith [mul_le_mul_of_nonneg_left hi hl.le]
    have hu : kernel ℓ x y ≤ 1 :=
      (le_abs_self _).trans (by simpa only [norm_eq_abs] using kernel_norm hl x y)
    have hp : 0 ≤ kernel ℓ x y := (exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-ℓ * |x-z|)) hp,
      mul_le_mul_of_nonneg_left hu (mul_nonneg hl.le (abs_nonneg (x-z)))]
  unfold potential
  rw [← integral_sub (kernel_integrable hl hh x) (kernel_integrable hl hh z)]
  refine le_trans (b := ∫ y, ℓ * |x-z| * h y) ?_ (by rw [integral_const_mul, hh.mass, mul_one])
  refine integral_mono_ae ((kernel_integrable hl hh x).sub (kernel_integrable hl hh z))
    (hh.integrable.const_mul _) ?_
  filter_upwards [hh.nonneg] with y hy
  simpa only [sub_mul] using mul_le_mul_of_nonneg_right (hk y) hy

theorem potential_dist (hl : 0 < ℓ) (hh : Density h) (x z : ℝ) :
    dist (potential ℓ h x) (potential ℓ h z) ≤ ℓ * |x-z| := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨potential_increment hl hh x z,by rw [abs_sub_comm]; exact potential_increment hl hh z x⟩

theorem potential_subsequence (hl : 0 < ℓ) {u : ℕ → ℝ → ℝ} (hu : ∀ n, Density (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ x, Tendsto (fun n => potential ℓ (u (φ n)) x) atTop (𝓝 (f x)) := by
  let v : ℕ → ℚ → Icc (0:ℝ) 1 :=
    fun n q => ⟨potential ℓ (u n) q, potential_bounds hl (hu n) q⟩
  obtain ⟨w,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq v
  have hc (x : ℝ) : CauchySeq (fun n => potential ℓ (u (φ n)) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x + ε/(3*ℓ) by
      exact lt_add_of_pos_right _ (by positivity))
    have hd : ℓ * |x-q| < ε/3 := by
      rw [abs_of_neg (sub_neg.mpr hq)]
      have ht := (lt_div_iff₀ (by positivity : 0 < 3*ℓ)).mp
        (show (q:ℝ)-x < ε/(3*ℓ) by linarith)
      linarith
    have ht : Tendsto (fun n => potential ℓ (u (φ n)) q) atTop (𝓝 (w q : ℝ)) :=
      (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp hv q)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    have h₁ := (potential_dist hl (hu (φ i)) x q).trans_lt hd
    have h₂ := (potential_dist hl (hu (φ j)) x q).trans_lt hd
    rw [dist_comm] at h₂
    have h₃ := hN i hi j hj
    exact (dist_triangle4 _ (potential ℓ (u (φ i)) q) (potential ℓ (u (φ j)) q) _).trans_lt
      (by linarith)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨φ,hφ,f,?_,hf⟩
  have hLip : LipschitzWith ⟨ℓ,hl.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq x z]
    exact le_of_tendsto ((hf x).dist (hf z)) (Eventually.of_forall fun n =>
      potential_dist hl (hu (φ n)) x z)
  exact hLip.continuous

#print axioms potential_increment
#print axioms potential_dist
#print axioms potential_subsequence
#check potential_subsequence
end Unified.Theory07
