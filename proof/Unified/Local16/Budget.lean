import Unified.ResolvePoissonLimit

/-!
Signed kernels. The compact-time budget uses the square of the actual
relative jump, rather than the (possibly nonintegrable) absolute first power.
The truncations below retain a kernel value or replace it by exactly zero.
-/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Signed

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω × Point → ℝ} {M K : ℝ}
  {t : ℝ≥0} {ω : Ω}

structure Budget (a : Index) (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) (K : ℝ) : Prop where
  remainder : IntegrableOn (fun p => psi (g (ω,p))) (before t) (intensity a)
  jumps : IntegrableOn (fun p => jump (g (ω,p)) ^ 2) (before t) (intensity a)
  cap : (∫ p in before t, jump (g (ω,p)) ^ 2 ∂intensity a) ≤ K

def restrictKernel (a : Index) (M : ℝ) (g : Ω × Point → ℝ) :=
  trunc (exhaustion a) (fun n => |M| + (n : ℝ)) g

theorem approx (a : Index) (M : ℝ) (h : MarkedPredictable F g) :
    Approx a F g (restrictKernel a M g) := by
  refine trunc_approx h _ ?_ _ (fun n => by positivity) ?_
  · intro p
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact monotone_spanningSets _ hk hn
  · exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left (abs_nonneg M))
      tendsto_natCast_atTop_atTop

omit m in
theorem alternatives (a : Index) (hb : ∀ z, |g z| ≤ M) (n : ℕ) (z : Ω × Point) :
    restrictKernel a M g n z = g z ∨ restrictKernel a M g n z = 0 := by
  by_cases hp : z.2 ∈ (exhaustion a n).carrier
  · have hz := abs_le.mp ((hb z).trans ((le_abs_self M).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg n : (0:ℝ) ≤ n))))
    left
    rw [restrictKernel, trunc, indicator_of_mem hp, min_eq_right hz.2, max_eq_right hz.1]
  · right
    rw [restrictKernel, trunc, indicator_of_notMem hp]

theorem Budget.restrict (b : Budget a g t ω K) (hg : MarkedPredictable F g)
    (hb : ∀ z, |g z| ≤ M) (n : ℕ) : Budget a (restrictKernel a M g n) t ω K := by
  let u := restrictKernel a M g n
  have hm : Measurable (fun p => u (ω,p)) :=
    ((approx a M hg).finite n).pred.measurable.comp (measurable_prodMk_left (x := ω))
  have hj (p : Point) : jump (u (ω,p)) ^ 2 ≤ jump (g (ω,p)) ^ 2 := by
    rcases alternatives a hb n (ω,p) with h | h
    · exact le_of_eq (congrArg (fun x => jump x ^ 2) h)
    · simp only [u, h, jump_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have hji : IntegrableOn (fun p => jump (u (ω,p)) ^ 2) (before t) (intensity a) := by
    refine b.jumps.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · exact ((measurable_const (a := (1 : ℝ))).sub hm.neg.exp).pow_const (2 : ℕ)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hj p
  refine ⟨?_, hji, (integral_mono hji b.jumps hj).trans b.cap⟩
  have hp : Measurable (fun p => psi (u (ω,p))) := (hm.neg.exp.sub_const 1).add hm
  refine b.remainder.mono' hp.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg _)]
  rcases alternatives a hb n (ω,p) with h | h
  · exact (congrArg psi h).le
  · rw [h, psi_zero]
    exact psi_nonneg _

omit m in
theorem Budget.twice (b : Budget a g t ω K) :
    area a (fun z => 2 * g z) t ω =
      2 * area a g t ω + ∫ p in before t, jump (g (ω,p)) ^ 2 ∂intensity a := by
  rw [area, area, ← integral_const_mul, ← integral_add (b.remainder.const_mul _) b.jumps]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [psi, jump, show -(2 * g (ω,p)) = -g (ω,p) + -g (ω,p) by ring, Real.exp_add]
  ring

theorem Budget.square (b : Budget a g t ω K) (D : MarkedPRM a P F) :
    Laplace.density a g (D.value g) t ω ^ 2 ≤ Real.exp K *
      Laplace.density a (fun z => 2 * g z) (D.value (fun z => 2 * g z)) t ω := by
  have he : D.value (fun z => 2 * g z) t ω = 2 * D.value g t ω := by
    unfold MarkedPRM.value raw
    rw [integral_const_mul, integral_const_mul, mul_sub]
  rw [Laplace.density, Laplace.density, he, b.twice, sq, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  linarith [b.cap]

theorem Budget.converges (b : Budget a g t ω K) (hg : MarkedPredictable F g)
    (hb : ∀ z, |g z| ≤ M) :
    Tendsto (fun n => area a (restrictKernel a M g n) t ω) atTop (𝓝 (area a g t ω)) := by
  have hc : Continuous psi := by unfold psi; fun_prop
  refine tendsto_integral_of_dominated_convergence _ ?_ b.remainder ?_ ?_
  · intro n
    exact (b.restrict hg hb n).remainder.aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (psi_nonneg _)]
    rcases alternatives a hb n (ω,p) with h | h
    · exact (congrArg psi h).le
    · rw [h, psi_zero]
      exact psi_nonneg _
  · exact ae_of_all _ fun p => hc.continuousAt.tendsto.comp ((approx a M hg).lim (ω,p))

end Unified.Local16.Signed
