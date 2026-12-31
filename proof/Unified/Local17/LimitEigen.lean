import Unified.Local17.NormalizedSeminorm

/-!
The limit step of positive-discrete-zoom-eigenfunction-proof.tex at 25b7dffd.
Only a weighted convergent subsequence is needed. Its existence and divergence
of the original norms are kept separate from this limit argument.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*} {V F : E → ℝ} {f : ℕ → E → ℝ}

theorem WeightedLimit.unit (t : WeightedLimit V f F) (hv : ∀ x, 0 < V x)
    (hn : ∀ n, HasWeightedNorm V (f n) 1) : HasWeightedNorm V F 1 := by
  constructor
  · rintro _ ⟨x, rfl⟩
    apply (div_le_iff₀ (hv x)).mpr
    exact le_of_tendsto (t.pointwise hv x).abs
      (.of_forall fun n => (hn n).bound hv x)
  · intro c hc
    by_contra! lt
    obtain ⟨n, he⟩ := (t ((1-c)/2) (half_pos (sub_pos.mpr lt))).exists
    suffices h : 1 ≤ (1-c)/2 + c by linarith
    apply (hn n).2
    rintro _ ⟨x, rfl⟩
    have hx : |F x| ≤ c * V x := (div_le_iff₀ (hv x)).mp (hc (mem_range_self x))
    rw [div_le_iff₀ (hv x), add_mul]
    calc
      _ = |(f n x - F x) + F x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (he x) hx)

theorem osc_limit {w : Option E → Option E → ℝ} {S : ℝ}
    (t : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) (ho : ∀ n, Osc w (f n) S) :
    Osc w F S := by
  have he (x) : Tendsto (fun n => extZero (f n) x) atTop (𝓝 (extZero F x)) := by
    cases x with
    | none => exact tendsto_const_nhds
    | some x => exact t x
  intro x y
  exact le_of_tendsto ((he x).sub (he y)).abs (.of_forall fun n => ho n x y)

variable [MeasurableSpace E] {P : Kernel E E} {J : E → ℝ} {r : ℝ}
    {l D : ℕ → ℝ} {h : ℕ → E → ℝ}

/-- The normalized resolvent identity passes through each actual kernel
integral by dominated convergence. No operator norm continuity is presumed. -/
theorem limit_eigen (hv : ∀ x, 0 < V x) (iv : ∀ x, Integrable V (P x))
    (mf : ∀ n, Measurable (f n)) (hn : ∀ n, HasWeightedNorm V (f n) 1)
    (hf : ∀ n x, 0 ≤ f n x) (t : WeightedLimit V f F)
    (tl : Tendsto l atTop (𝓝 r)) (td : Tendsto D atTop atTop)
    (hrec : ∀ n x, act P (f n) x = l n * (f n x - J x / D n)) :
    Measurable F ∧ HasWeightedNorm V F 1 ∧
      ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x := by
  have pt := t.pointwise hv
  have mF := measurable_of_tendsto_metrizable mf (tendsto_pi_nhds.mpr pt)
  have unit := t.unit hv hn
  have nonneg (x) := ge_of_tendsto (pt x) (.of_forall fun n => hf n x)
  have upper (x) : F x ≤ V x := by
    simpa only [one_mul] using (le_abs_self _).trans (unit.bound hv x)
  refine ⟨mF, unit, fun x => ⟨nonneg x, upper x,
    (iv x).mono_nonneg mF.aestronglyMeasurable (ae_of_all _ nonneg) (ae_of_all _ upper), ?_⟩⟩
  have tp : Tendsto (fun n => act P (f n) x) atTop (𝓝 (act P F x)) := by
    apply tendsto_integral_of_dominated_convergence (F := f) V
      (fun n => (mf n).aestronglyMeasurable) (iv x)
    · intro n
      exact ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs, one_mul] using (hn n).bound hv y
    · exact ae_of_all _ pt
  have tj : Tendsto (fun n => J x / D n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop td
  have tr := tl.mul ((pt x).sub tj)
  rw [sub_zero] at tr
  exact tendsto_nhds_unique tp (tr.congr fun n => (hrec n x).symm)

theorem extracted_resolvent_eigen (hv : ∀ x, 0 < V x) (iv : ∀ x, Integrable V (P x))
    (mj : Measurable J) (hj : ∀ x, 0 ≤ J x)
    (hi : ∀ n x, Integrable ((act P)^[n] J) (P x))
    (hr : 0 < r) (hl : ∀ n, r < l n) (hd : ∀ n, 1 ≤ D n)
    (tl : Tendsto l atTop (𝓝 r)) (td : Tendsto D atTop atTop)
    (hn : ∀ n, HasWeightedNorm V (h n) (D n))
    (hs : ∀ n, WeightedLimit V (sums P J (l n)) (h n))
    (t : WeightedLimit V (fun n => normalize (D n) (h n)) F) :
    Measurable F ∧ HasWeightedNorm V F 1 ∧
      ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x := by
  have dp (n) := zero_lt_one.trans_le (hd n)
  have lp (n) := hr.trans (hl n)
  have pt (n) := (hs n).pointwise hv
  refine limit_eigen (J := J) hv iv ?_ (fun n => (hn n).normalize_one (dp n)) ?_ t tl td ?_
  · intro n
    exact (measurable_of_tendsto_metrizable (fun i => measurable_sums mj i)
      (tendsto_pi_nhds.mpr (pt n))).div_const _
  · intro n x
    obtain ⟨lo, le, _⟩ := normalized_bounds hv hj (lp n) (dp n) (hn n) (pt n) 0 x
    exact lo.trans le
  · intro n x
    have e := normalized_recursion mj hj hv iv hi (lp n) (dp n) (hn n) (pt n) x
    rw [e, add_sub_cancel_left, mul_inv_cancel_left₀ (lp n).ne']

end Unified.Local17
