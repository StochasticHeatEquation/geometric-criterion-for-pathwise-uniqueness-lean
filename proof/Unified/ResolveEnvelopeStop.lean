import Unified.ResolveEnvelopePower
import Unified.HolderStop

/-! Closing two moment bounds uniformly over energy stops and taking the
monotone limit on almost every spatial line. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular.Envelope
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D : ℝ≥0} {a j q : ℝ} {C : ℝ≥0∞} {L : ℕ}

/-- The small-slope comparison closes the lower exponent first. The same
centered inequality now also controls the larger exponent. -/
lemma stopped_uniform (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hjq : j < q) (hq2 : q < 2) (hC : C < ∞)
    (L : ℕ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {u : Paths.Field Ω}
      {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → (∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L) →
      (∀ τ, IsStoppingTime F τ → ValueBound P τ ξ X u D a j q C) →
      ∀ n,
      ∀ᵐ x ∂volume, line (source P (limitStop ξ u j n) u q D) x ≤ A := by
  let k := cut ((D:ℝ)+2) a
  have hk : Measurable k := measurable_cut _ _
  have hki : (∫⁻ z, k z) < ∞ := cut_finite (by positivity) ha ha2
  obtain ⟨d,hd,hd',he⟩ := small_slope hC hki
  have hU := ENNReal.rpow_lt_top_of_nonneg (x:=(2:ℝ≥0∞)) (sub_nonneg.mpr hj) (by simp)
  obtain ⟨B,hB,hb⟩ := small_power (zero_lt_one.trans_le hj) hjq hd hd' hU
  obtain ⟨A,hA,hjA⟩ := line_power_uniform (j:=j) hD ha ha2 hj (hjq.trans hq2) hC L hd' hB hb
  have hq := hj.trans hjq.le
  let V := (2:ℝ≥0∞)^(q-1)
  have hV : V < ∞ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq) (by simp)
  obtain ⟨Z,hZ,hqZ⟩ := line_power_uniform (j:=j) (q:=q) hD ha ha2 hq hq2 hC L hV
    ENNReal.zero_lt_top (fun _ => le_add_self)
  have h2A : 2*A < ∞ := ENNReal.mul_lt_top (by simp) hA
  refine ⟨Z + V*C * ((∫⁻ z, k z) * (2*A)),ENNReal.add_lt_top.mpr
    ⟨hZ,ENNReal.mul_lt_top (ENNReal.mul_lt_top hV hC) (ENNReal.mul_lt_top hki h2A)⟩,?_⟩
  intro Ω m P inst F c rc u X ξ h hf hL hv n
  let τ := limitStop ξ u j n
  have hτ : IsStoppingTime F τ := limitStop_time h.initial_measurable h.predictable j n
  let G := source P τ u j D
  have hm : Measurable G := source_measurable h.predictable hτ _ _
  have hi : (∫⁻ p, G p) < ∞ := (limitStop_bound h.predictable (zero_le_one.trans hj)
    hτ D).trans_lt (by simp)
  have hab := avg_absorb (line_meas hk) (line_meas hm) ((line_int hm).trans_lt hi)
    hA (ENNReal.mul_lt_top hd' hC) (by rwa [line_int hk]) (hjA h hf hL hτ hi (hv τ hτ))
  filter_upwards [hqZ h hf hL hτ hi (hv τ hτ)] with x hx
  refine hx.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  rw [← line_int hk]
  exact avg_le h2A hab x

theorem bound_uniform (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hjq : j < q) (hq2 : q < 2) (hC : C < ∞)
    (L : ℕ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {u : Paths.Field Ω}
      {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → (∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L) →
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞) →
      (∀ τ, IsStoppingTime F τ → ValueBound P τ ξ X u D a j q C) →
      ∀ᵐ x : ℝ ∂volume,
      (∫⁻ t in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u t.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ A := by
  obtain ⟨A,hA,hs⟩ := stopped_uniform hD ha ha2 hj hjq hq2 hC L
  refine ⟨A,hA,?_⟩
  intro Ω m P inst F c rc u X ξ h hf hL hc hv
  have hb := hs h hf hL hv
  let τ := limitStop ξ u j
  have hτ := limitStop_time h.initial_measurable h.predictable j
  have he := limitStop_cover h.predictable (zero_le_one.trans hj) hc ξ D
  filter_upwards [ae_all_iff.mpr hb] with x hx
  let f := fun n t => moment P (τ n) u q (t,x)
  have hm (n : ℕ) : Measurable (f n) :=
    (moment_measurable h.predictable (hτ n) q).comp measurable_prodMk_right
  have hmono (t : ℝ) : Monotone (fun n => {ω | (t.toNNReal : WithTop ℝ≥0) ≤ τ n ω}) :=
    fun _ _ hnk ω hw => (show (t.toNNReal : WithTop ℝ≥0) ≤ τ _ ω from hw).trans
      (limitStop_mono ξ u j ω hnk)
  have hmf : Monotone f := fun _ _ hnk t => lintegral_mono_set (hmono t hnk)
  refine le_trans (b:=∫⁻ t in Ioc (0:ℝ) (D:ℝ), ⨆ n, f n t) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hc' : ∀ᵐ ω ∂P, ω ∈ ⋃ n, {ω | (t.toNNReal : WithTop ℝ≥0) ≤ τ n ω} := by
      filter_upwards [he] with ω hw
      obtain ⟨n,hn⟩ := hw
      exact mem_iUnion.mpr ⟨n,(WithTop.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans hn⟩
    have hlim := setLIntegral_iUnion_of_directed (μ:=P)
      (fun ω => (u t.toNNReal ω x : ℝ≥0∞)^q) (hmono t).directed_le
    rw [Measure.restrict_eq_self_of_ae_mem hc'] at hlim
    exact hlim.le
  rw [lintegral_iSup hm hmf]
  exact iSup_le fun n => by simpa only [source_line] using hx n

lemma stopped (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hjq : j < q) (hq2 : q < 2) (hC : C < ∞)
    (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    (hv : ∀ τ, IsStoppingTime F τ → ValueBound P τ ξ X u D a j q C) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ n,
      ∀ᵐ x ∂volume, line (source P (limitStop ξ u j n) u q D) x ≤ A := by
  obtain ⟨A,hA,he⟩ := stopped_uniform hD ha ha2 hj hjq hq2 hC L
  exact ⟨A,hA,he h hf hL hv⟩

theorem bound (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hjq : j < q) (hq2 : q < 2) (hC : C < ∞)
    (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞)
    (hv : ∀ τ, IsStoppingTime F τ → ValueBound P τ ξ X u D a j q C) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᵐ x : ℝ ∂volume,
      (∫⁻ t in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u t.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ A := by
  obtain ⟨A,hA,he⟩ := bound_uniform hD ha ha2 hj hjq hq2 hC L
  exact ⟨A,hA,he h hf hL hc hv⟩

end Unified.Regular.Envelope
#print axioms Unified.Regular.Envelope.bound_uniform
#print axioms Unified.Regular.Envelope.bound
