import Unified.Theory14.Localized
import Unified.Theory13.Escape
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open MeasureTheory Filter Topology Set Unified.Theory14
open scoped NNReal ENNReal

namespace SHEUnified

/-- No monotonicity of the levels, hitting events, or stopping times is required. -/
theorem safe_extraction {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {R : ℕ → ℝ} {s : ℝ}
    (pos : ∀ n, 0 < R n) (high : ∀ b : ℝ, ∃ n, b < R n)
    (bound : ∀ n, P.real (E n) ≤ s / R n) :
    ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E (k n) := by
  let a (n : ℕ) := (1/2 : ℝ) ^ n
  have hs : Summable a := summable_geometric_of_abs_lt_one (by norm_num)
  have small (n : ℕ) : ∃ i, P (E i) ≤ ENNReal.ofReal (a n) := by
    have ha : 0 < a n := by unfold a; positivity
    obtain ⟨i,hi⟩ := high (s / a n)
    refine ⟨i,?_⟩
    rw [← ofReal_measureReal (measure_ne_top P (E i))]
    apply ENNReal.ofReal_le_ofReal
    apply (bound i).trans
    rw [div_le_iff₀ (pos i),mul_comm]
    exact ((div_lt_iff₀ ha).mp hi).le
  choose k hk using small
  refine ⟨k,ae_eventually_notMem (s := fun n => E (k n)) ?_⟩
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hk)

/-- Fatou for a terminal observable whose stopped versions stabilize
on almost every path. No integrable upper bound on the overshoot is used. -/
theorem safe_fatou {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℝ} {s : ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (S n)) (hp : ∀ n, 0 ≤ᵐ[P] S n)
    (hi : ∀ n, Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ s)
    (agree : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y ω = S n ω) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ s := by
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (S n ω)
  let X (ω : Ω) := liminf (fun n => f n ω) atTop
  have hf (n) : Measurable (f n) := (hm n).ennreal_ofReal
  have hx : Measurable X := Measurable.liminf hf
  have hs : 0 ≤ s := (integral_nonneg_of_ae (hp 0)).trans (hi 0).2
  have hb : (∫⁻ ω, X ω ∂P) ≤ ENNReal.ofReal s := by
    refine (lintegral_liminf_le (u := atTop) hf).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n => ?_))
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (hp n)]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  have nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ S n ω := ae_all_iff.mpr hp
  have he : Y =ᵐ[P] fun ω => (X ω).toReal := by
    filter_upwards [agree,nonneg] with ω ha hpos
    have ht : Tendsto (fun n => f n ω) atTop (𝓝 (ENNReal.ofReal (Y ω))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [ha] with n hn
      exact congrArg ENNReal.ofReal hn
    have hx' : X ω = ENNReal.ofReal (Y ω) := ht.liminf_eq
    obtain ⟨n,hn⟩ := ha.exists
    rw [hx',hn,ENNReal.toReal_ofReal (hpos n)]
  have hfin := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(integrable_toReal_of_lintegral_ne_top hx.aemeasurable hfin).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_toReal hx.aemeasurable (ae_lt_top hx hfin)]
  simpa only [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- Two successful simulations agree by comparing in both directions on
the same set of timed marks. The rejected marks need not be enumerable. -/
theorem common_path_terminal {M : Type} {d : ℕ} {v : ℝ} {S : Scheme d M}
    {f : State d} {clock : M → ℝ} {flow : ℝ → ℝ → State d →o State d} {A : Set M}
    (hv : 0 < v) (simple : InjOn clock A)
    (p q : Unified.Theory14.Path S f v clock flow A) :
    p.state v = q.state v := by
  have cmp (u w : Unified.Theory14.Path S f v clock flow A) : u.state v ≤ w.state v := by
    obtain ⟨es,tail,hu,hw⟩ := merge_paths u w hv (Subset.refl A) simple
    rw [hu,hw]
    exact tail.monotone (S.compare_run es le_rfl)
  exact le_antisymm (cmp p q) (cmp q p)

/-- A family of one-layer simulations suffices. There is no premise about
pairs of layers, and no path information on a layer that has already exited. -/
theorem safe_path_limit {Ω M : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {v : ℝ} {S : Scheme d M} {f : State d}
    {clock : M → ℝ} {flow : ℝ → ℝ → State d →o State d} {A : Ω → Set M}
    {E : ℕ → Set Ω} {R : ℕ → ℝ} {s : ℝ} {Y : ℕ → Ω → State d} {Z : ℕ → Ω → ℝ}
    (w : State d → ℝ) (hv : 0 < v) (simple : ∀ᵐ ω ∂P, InjOn clock (A ω))
    (pos : ∀ n, 0 < R n) (high : ∀ b : ℝ, ∃ n, b < R n)
    (bound : ∀ n, P.real (E n) ≤ s / R n)
    (hm : ∀ n, Measurable (Y n)) (hz : ∀ n, Measurable (Z n))
    (hp : ∀ n, 0 ≤ᵐ[P] Z n)
    (hi : ∀ n, Integrable (Z n) P ∧ (∫ ω, Z n ω ∂P) ≤ s)
    (ok : ∀ n, ∀ᵐ ω ∂P, ω ∉ E n → w (Y n ω) = Z n ω ∧
      ∃ p : Unified.Theory14.Path S f v clock flow (A ω), Y n ω = p.state v) :
    ∃ W : Ω → State d, Measurable W ∧
      (∀ᵐ ω ∂P, ∀ n, ω ∉ E n → W ω = Y n ω) ∧
      Integrable (fun ω => w (W ω)) P ∧ (∫ ω, w (W ω) ∂P) ≤ s ∧
      ∀ᵐ ω ∂P, ∃ p : Unified.Theory14.Path S f v clock flow (A ω), W ω = p.state v := by
  obtain ⟨k,safe⟩ := safe_extraction pos high bound
  let B (ω : Ω) := limUnder atTop (fun n => Y (k n) ω)
  have lim : ∀ᵐ ω ∂P, ∀ i, ω ∉ E i →
      Tendsto (fun n => Y (k n) ω) atTop (𝓝 (Y i ω)) := by
    filter_upwards [safe,simple,ae_all_iff.mpr ok] with ω hs hu hh i h
    obtain ⟨p,hp⟩ := (hh i h).2
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with n hn
    obtain ⟨q,hq⟩ := (hh (k n) hn).2
    exact hp.trans ((common_path_terminal hv hu p q).trans hq.symm)
  have mb : AEMeasurable B P := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hm (k n)).aemeasurable)
    filter_upwards [lim,safe] with ω hl hs
    obtain ⟨n,hn⟩ := hs.exists
    exact tendsto_nhds_limUnder ⟨_,hl (k n) hn⟩
  let W := mb.mk B
  have agree : ∀ᵐ ω ∂P, ∀ i, ω ∉ E i → W ω = Y i ω := by
    filter_upwards [mb.ae_eq_mk,lim] with ω he hl i h
    exact he.symm.trans (hl i h).limUnder_eq
  have massEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, w (W ω) = Z (k n) ω := by
    filter_upwards [agree,safe,ae_all_iff.mpr ok] with ω ha hs hh
    filter_upwards [hs] with n hn
    exact (congrArg w (ha (k n) hn)).trans (hh (k n) hn).1
  have weight := safe_fatou (P := P) (S := fun n => Z (k n)) (Y := fun ω => w (W ω))
    (fun n => hz (k n)) (fun n => hp (k n)) (fun n => hi (k n)) massEq
  refine ⟨W,mb.measurable_mk,agree,weight.1,weight.2,?_⟩
  filter_upwards [agree,safe,ae_all_iff.mpr ok] with ω ha hs hh
  obtain ⟨n,hn⟩ := hs.exists
  obtain ⟨p,hp⟩ := (hh (k n) hn).2
  exact ⟨p,(ha (k n) hn).trans hp⟩

end SHEUnified
