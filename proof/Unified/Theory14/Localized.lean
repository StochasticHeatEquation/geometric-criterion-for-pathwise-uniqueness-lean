import Unified.Theory14.Site

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {T : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A measurable terminal version without a measurable choice of a safe
level. Once one level is safe, all subsequent terminal coordinates agree. -/
theorem terminal_version (τ : ℕ → Ω → WithTop ℝ≥0)
    (X : ℕ → ℝ≥0 × Ω → ℤ → ℝ)
    (meas : ∀ n, ∀ i ∈ D, Measurable fun ω => X n (T,ω) i)
    (safe : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω)
    (consistent : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω →
      ∀ k ≥ n, X k (T,ω) = X n (T,ω)) :
    ∃ Y : Ω → Vec D, Measurable Y ∧ ∀ᵐ ω ∂P,
      ∀ n, (T : WithTop ℝ≥0) < τ n ω → Y ω = pack D (X n (T,ω)) := by
  let Z (n : ℕ) (ω : Ω) := pack D (X n (T,ω))
  let W (ω : Ω) := limUnder atTop (fun n => Z n ω)
  have hm (n : ℕ) : Measurable (Z n) :=
    measurable_pi_iff.mpr fun j =>
      (meas n (coord j) (D.orderIsoOfFin rfl j).property).real_toNNReal
  have lim : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω →
      Tendsto (fun k => Z k ω) atTop (𝓝 (Z n ω)) := by
    filter_upwards [consistent] with ω hc n hn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    exact congrArg (pack D) (hc n hn k hk).symm
  have hw : AEMeasurable W P := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hm n).aemeasurable)
    filter_upwards [lim,safe] with ω hl hs
    obtain ⟨n,hn⟩ := hs
    exact tendsto_nhds_limUnder ⟨_,hl n hn⟩
  refine ⟨hw.mk W,hw.measurable_mk,?_⟩
  filter_upwards [hw.ae_eq_mk,lim] with ω he hl n hn
  exact he.symm.trans (hl n hn).limUnder_eq

theorem pack_zero_extension (x : Vec D) : pack D (ext0 x) = x := by
  funext j
  obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
  change (ext0 x (coord (site i))).toNNReal = x (site i)
  rw [coord_site]
  simp [ext0,i.property]

theorem ext0_nonneg (x : Vec D) (i : ℤ) : 0 ≤ ext0 x i := by
  unfold ext0
  split
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem laplace_ext (L : Model D) (w : Vec D) {x : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) :
    laplace L x (ext0 w) = test L.l (pack D x) w := by
  rw [← test_pack L hx (fun i _ => ext0_nonneg w i),pack_zero_extension]

/-- Input fields match the surviving layers of Theory13.Horizon. The last
hypothesis is exactly the pathwise localization output after forgetting
the separate mass variable. No terminal measurability or finiteness of
the unstopped arrivals is postulated. -/
theorem localized_covariance [StandardBorelSpace Ω] (L : Model D)
    (hT : 0 < T) (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (N : ℤ → Ω → Measure Raw) (I : Input P (intensity L T) (points D N))
    (τ : ℕ → Ω → WithTop ℝ≥0) (X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ)
    (meas : ∀ n, ∀ i ∈ D, Measurable fun ω => X n (T,ω) i)
    (pos : ∀ n ω (r : ℝ≥0), (r : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, 0 ≤ X n (r,ω) i)
    (left : ∀ n ω (r : ℝ≥0), 0 < r → (r : WithTop ℝ≥0) ≤ τ n ω → ∀ i ∈ D,
      Tendsto (fun t => X n (t,ω) i) (𝓝[<] r) (𝓝 (U n (r,ω) i)))
    (consistent : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω →
      ∀ k ≥ n, X k (T,ω) = X n (T,ω))
    (initial : ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ D, X n (0,ω) i = f i)
    (hd : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω →
      Dynamics L T (points D N ω) (pack D (X n (0,ω)))
        (sample D (X n) ω) (sample D (U n) ω))
    (localize : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω ∧
      (arrivals L N (τ n) (U n) ω).Finite) :
    ∃ Y : Ω → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, Y ω i = X n (T,ω) i) ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P := by
  have safe : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω := by
    filter_upwards [localize] with ω h
    exact ⟨h.choose,h.choose_spec.1⟩
  obtain ⟨W,mw,hw⟩ := terminal_version τ X meas safe consistent
  have me : Measurable fun ω => ext0 (W ω) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D
    · simp only [ext0,dite_eq_left hi]
      exact ((measurable_pi_apply _).comp mw).coe_nnreal_real
    · simp only [ext0,dite_eq_right hi]
      exact measurable_const
  refine ⟨fun ω => ext0 (W ω),me,fun ω i => ext0_nonneg _ _,?_,?_⟩
  · filter_upwards [hw] with ω hw' n hn i hi
    rw [hw' n hn,pack_ext0 (pos n ω T hn),ite_eq_left hi]
  intro x y hx hy
  simp_rw [laplace_ext L _ hx,laplace_ext L _ hy]
  refine I.path_covariance (scheme L) (pack D f) (NNReal.coe_pos.mpr hT) time
    (flow L) mw (simple I) ?_ L.hl _ _
  filter_upwards [hw,localize,ae_all_iff.mpr hd,ae_all_iff.mpr initial] with ω hw' hl hh h0
  obtain ⟨n,hn,hfin⟩ := hl
  have hu (r : ℝ≥0) (hr : r ∈ Ioc 0 T) (i : ℤ) (hi : i ∈ D) : 0 ≤ U n (r,ω) i := by
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hr.1⟩
    have ht := (WithTop.coe_le_coe.mpr hr.2).trans hn.le
    apply ge_of_tendsto (left n ω r hr.1 ht i hi)
    filter_upwards [self_mem_nhdsWithin] with u hr'
    exact pos n ω u ((WithTop.coe_lt_coe.mpr hr').trans_le ht) i hi
  have fin := taken_of_localization hn hfin hu
  have dyn := hh n hn
  have he : pack D (X n (0,ω)) = pack D f := by
    funext j
    obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
    have ht : (↑(0 : ℝ≥0) : WithTop ℝ≥0) < τ n ω :=
      (WithTop.coe_le_coe.mpr hT.le).trans_lt hn
    exact NNReal.coe_injective ((pack_site (pos n ω 0 ht) i).trans
      ((h0 n i i.property).trans (pack_site hf i).symm))
  rw [he] at dyn
  refine ⟨dyn.interlaces.path fin,?_⟩
  change W ω = sample D (X n) ω (T : ℝ)
  simpa [sample] using hw' n hn

end Unified.Theory14.Dual
