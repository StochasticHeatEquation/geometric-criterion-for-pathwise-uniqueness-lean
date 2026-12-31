import RigidClosure.TestControl

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}


/-- A single sequence of nonzero states works at zero for every
compact test, every Y level above zero, and the original eigenfunction. -/
theorem Spectral.zero_probe (e : Spectral K k ρ Φ) :
    ∃ q : ℕ → Physical.State,
      Tendsto (fun n => Y (q n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Φ (q n).val) atTop (𝓝 0) ∧
      ∀ g, Tendsto (fun n => reads g (q n).val) atTop (𝓝 0) := by
  let a (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have ha (n) : 0 < a n := by unfold a; positivity
  have la : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p (n : ℕ) : FM := ⟨ENNReal.ofReal (a n) • Measure.dirac (0:ℝ),by
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have scale (n) (u : ℝ → ℝ) : (∫ x, u x ∂(p n : Measure ℝ)) = a n * u 0 := by
    change (∫ x, u x ∂(ENNReal.ofReal (a n) • Measure.dirac (0:ℝ))) = _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (ha n).le,integral_dirac,smul_eq_mul]
  have hY n : moment (p n) 128 = a n * heatKernel 128 0 := scale _ _
  have nz (n) : p n ≠ 0 := by
    have h := hY n
    intro e'
    rw [e',moment_zero] at h
    exact (mul_pos (ha n) (heatKernel_pos (by norm_num) _)).ne h
  let q n : Physical.State := ⟨p n,nz n⟩
  have lim (u : ℝ → ℝ) : Tendsto (fun n => ∫ x, u x ∂(p n : Measure ℝ)) atTop (𝓝 0) := by
    simp_rw [scale]
    simpa using la.mul_const (u 0)
  have h : Tendsto (fun n => Y (q n)) atTop (𝓝 0) := lim _
  refine ⟨q,h,?_,fun g => lim g⟩
  have pw : Tendsto (fun n => Y (q n) ^ (1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (show (1/4:ℝ) ≠ 0 by norm_num)] using
      h.rpow_const (p:=(1/4:ℝ)) (Or.inr (by norm_num))
  apply squeeze_zero (fun n => (e.weight (q n).val).1) _ pw
  intro n
  exact (e.weight _).2.trans (mul_le_of_le_one_right
    (Real.rpow_nonneg (yp _).le _) (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (zn (q n))) (by norm_num)))

theorem Spectral.all_tests (e : Spectral K k ρ Φ) (h : nearTests Φ)
    (hL : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Theory06.Vague.Test) (δ : ℝ), 0 < δ ∧
      ∀ μ ν : FM, moment μ 128 ≤ L → moment ν 128 ≤ L →
        (∀ i, |reads (g i) μ - reads (g i) ν| < δ) → |Φ μ - Φ ν| < ε := by
  obtain ⟨m,g,δ,hd,ha⟩ := h L hL (ε/2) (half_pos he)
  obtain ⟨q,hq,hf,ht⟩ := e.zero_probe
  have ev : ∀ᶠ n in atTop, ∀ i, |reads (g i) (q n).val| < δ/2 :=
    eventually_all.mpr fun i => (ht (g i)).abs.eventually
      (gt_mem_nhds (by simpa using half_pos hd : |(0:ℝ)| < δ/2))
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hq.eventually (gt_mem_nhds hL)).and
    ((hf.eventually (gt_mem_nhds (half_pos he))).and ev)).exists
  have zero (μ : FM) (hm : moment μ 128 ≤ L)
      (small : ∀ i, |reads (g i) μ| < δ/2) : |Φ μ - Φ 0| < ε := by
    rw [e.at_zero,sub_zero,abs_of_nonneg (e.weight μ).1]
    by_cases h0 : μ = 0
    · rwa [h0,e.at_zero]
    have hb := ha ⟨μ,h0⟩ (q n) hm h₁.le (fun i => by
      apply (abs_sub _ _).trans_lt
      exact (add_lt_add (small i) (h₃ i)).trans_eq (add_halves δ))
    change |Φ μ - Φ (q n).val| ≤ ε/2 at hb
    linarith [(le_abs_self _).trans hb]
  refine ⟨m,g,δ/2,half_pos hd,?_⟩
  intro μ ν hm hn hu
  have rz (j) : reads (g j) 0 = 0 := by
    change (∫ x, g j x ∂(0 : Measure ℝ)) = 0
    simp
  by_cases z : ν = 0
  · subst ν
    exact zero _ hm fun i => by simpa only [rz,sub_zero] using hu i
  by_cases v : μ = 0
  · subst μ
    rw [abs_sub_comm]
    exact zero _ hn fun i => by simpa only [rz,zero_sub,abs_neg] using hu i
  exact (ha ⟨μ,v⟩ ⟨ν,z⟩ hm hn (fun i => (hu i).trans (half_lt_self hd))).trans_lt
    (half_lt_self he)

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.Spectral.zero_probe
#print axioms Unified.JointTransport.Rigidity.Spectral.zero_probe
#check @Unified.JointTransport.Rigidity.Spectral.all_tests
#print axioms Unified.JointTransport.Rigidity.Spectral.all_tests
