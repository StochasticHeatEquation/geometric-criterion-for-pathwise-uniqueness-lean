import SHEUnified.SafeLimits
import Unified.Theory14.Interlace
import Unified.Theory14.Actual

open MeasureTheory ProbabilityTheory Filter Topology Set Unified.Theory14
open scoped NNReal ENNReal

namespace SHEUnified
variable {d : ℕ} {M Ω : Type} {v l : ℝ}
    {S : Scheme d M} {f : State d} {clock : M → ℝ}
    {F : ℝ → ℝ → State d →o State d} {A B : Set M}
    {X U Y V : ℝ → State d}

/-- Erasing only rejected points preserves every interlacing identity.
No enumeration of the erased points or measurability of the path is required. -/
theorem retain_accepted (original : Interlaces S f v clock F A X U)
    (sub : B ⊆ A) (retain : acceptedSet S v clock A U ⊆ B) :
    Interlaces S f v clock F B X U ∧
      acceptedSet S v clock B U = acceptedSet S v clock A U := by
  have same : acceptedSet S v clock B U = acceptedSet S v clock A U := by
    apply Subset.antisymm
    · exact fun _ h => ⟨sub h.1,h.2⟩
    · exact fun _ h => ⟨retain h,h.2⟩
  refine ⟨⟨original.init,?_,?_,?_⟩,same⟩
  · intro s p hp hs hsp hv gap
    rw [same] at gap
    exact original.before s p (sub hp) hs hsp hv gap
  · rw [same]
    exact original.jump
  · rw [same]
    exact original.quiet

/-- The window simulation can have its own pre-state function. On
retaining all accepted points, comparison in both directions identifies
its terminal value with that of the original chain. -/
theorem same_after_window (hv : 0 < v) (simple : InjOn clock A)
    (original : Interlaces S f v clock F A X U)
    (fin : (acceptedSet S v clock A U).Finite)
    (sub : B ⊆ A) (retain : acceptedSet S v clock A U ⊆ B)
    (window : Interlaces S f v clock F B Y V)
    (small : (acceptedSet S v clock B V).Finite) :
    X v = Y v := by
  obtain ⟨truncated,eq⟩ := retain_accepted original sub retain
  exact common_path_terminal hv (simple.mono sub)
    (truncated.path (eq.symm ▸ fin)) (window.path small)

/-- Sigma-finiteness is enough to cover an arbitrary finite set of
timed marks, even when their times and marks depend on a sample. -/
theorem eventual_cover [MeasurableSpace M] (η : Measure M) [SigmaFinite η]
    {Q : Set (ℝ × M)} (hq : Q.Finite) :
    ∀ᶠ n : ℕ in atTop, Q ⊆ univ ×ˢ spanningSets η n := by
  simp only [Set.subset_def]
  apply hq.eventually_all.mpr
  intro p _
  obtain ⟨m,hm⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets η n by
    rw [iUnion_spanningSets]
    exact mem_univ _)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ⟨mem_univ _,monotone_spanningSets η hn hm⟩

/-- The same limiting terminal variable works for both tests and
their product. No global measurability of the original version is
needed and no second moment of the chain itself is assumed. -/
theorem covariance_of_eventual_equality [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → State d} {Z : ℕ → Ω → State d}
    (hl : 0 < l) (hm : ∀ n, Measurable (Z n))
    (hs : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T ω = Z n ω)
    (x y : State d)
    (hc : ∀ n, 0 ≤ covariance (fun ω => test l x (Z n ω)) (fun ω => test l y (Z n ω)) P) :
    AEMeasurable T P ∧
      0 ≤ covariance (fun ω => test l x (T ω)) (fun ω => test l y (T ω)) P := by
  have ht : AEMeasurable T P := by
    apply aemeasurable_of_tendsto_metrizable_ae (f := Z) atTop (fun n => (hm n).aemeasurable)
    filter_upwards [hs] with ω h using tendsto_const_nhds.congr' h
  have lim (z : State d) :
      Tendsto (fun n => ∫ ω, test l z (Z n ω) ∂P) atTop (𝓝 (∫ ω, test l z (T ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((measurable_test l z).comp (hm n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (fun ω => bound_test hl z (Z n ω))) ?_
    filter_upwards [hs] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn using congrArg (test l z) hn
  have formula (W : Ω → State d) (hw : AEMeasurable W P) :
      covariance (fun ω => test l x (W ω)) (fun ω => test l y (W ω)) P =
        (∫ ω, test l (x+y) (W ω) ∂P) -
        (∫ ω, test l x (W ω) ∂P) * (∫ ω, test l y (W ω) ∂P) := by
    have lp (z : State d) : MemLp (fun ω => test l z (W ω)) 2 P :=
      MemLp.of_bound ((measurable_test l z).comp_aemeasurable hw).aestronglyMeasurable
        1 (ae_of_all _ (fun ω => bound_test hl z (W ω)))
    rw [covariance_eq_sub (lp x) (lp y)]
    simp only [test_add, Pi.mul_def]
  refine ⟨ht,?_⟩
  rw [formula T ht]
  apply ge_of_tendsto ((lim (x+y)).sub ((lim x).mul (lim y)))
  refine Eventually.of_forall fun n => ?_
  exact (hc n).trans_eq (formula (Z n) (hm n).aemeasurable)

end SHEUnified
