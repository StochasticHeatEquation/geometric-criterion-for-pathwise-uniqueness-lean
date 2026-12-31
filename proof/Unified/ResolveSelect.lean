import Unified.ResolveProbe

/-! A single Borel representative for conditional averages across all
admissible laws. Covers need not be nested and cells may be empty. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve

namespace Selection
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → State} {L : Ω → ℝ}

theorem cell {S : Set State} (hS : MeasurableSet S)
    (hm : Measurable ξ) (hl : Integrable L P)
    {x ε : ℝ} (he : 0 < ε)
    (h : ∀ A : Set State, MeasurableSet A → A ⊆ S → P (ξ ⁻¹' A) ≠ 0 →
      |x - (∫ ω in ξ ⁻¹' A, L ω ∂P) / P.real (ξ ⁻¹' A)| ≤ ε) :
    ∀ᵐ ω ∂P, ξ ω ∈ S →
      |x - P[L | MeasurableSpace.comap ξ inferInstance] ω| ≤ 2 * ε := by
  let g := MeasurableSpace.comap ξ inferInstance
  have hg : g ≤ m := hm.comap_le
  let Y := P[L | g]
  have hy : Measurable[g] Y := stronglyMeasurable_condExp.measurable
  have hi : Integrable Y P := integrable_condExp
  have htest (U : Set Ω) (hu : MeasurableSet[g] U) (hs : U ⊆ ξ ⁻¹' S) (hp : P U ≠ 0) :
      |x - (∫ ω in U, Y ω ∂P) / P.real U| ≤ ε := by
    obtain ⟨A,ha,heq⟩ := MeasurableSpace.measurableSet_comap.mp hu
    have he' : ξ ⁻¹' (A ∩ S) = U := by
      rw [preimage_inter,heq,inter_eq_self_of_subset_left hs]
    have h' := h (A ∩ S) (ha.inter hS) inter_subset_right (by rwa [he'])
    rw [he'] at h'
    rwa [show (∫ ω in U, Y ω ∂P) = ∫ ω in U, L ω ∂P from setIntegral_condExp hg hl hu]
  have hs : MeasurableSet[g] (ξ ⁻¹' S) := ⟨S,hS,rfl⟩
  have hupper : P ((ξ ⁻¹' S) ∩ {ω | x + 2*ε < Y ω}) = 0 := by
    let U := (ξ ⁻¹' S) ∩ {ω | x + 2*ε < Y ω}
    have hu : MeasurableSet[g] U := hs.inter (measurableSet_lt measurable_const hy)
    by_contra hp
    have hp' : 0 < P.real U := ENNReal.toReal_pos hp (measure_ne_top P _)
    have hh : x + 2*ε ≤ (∫ ω in U, Y ω ∂P) / P.real U := by
      apply (le_div_iff₀ hp').mpr
      rw [mul_comm,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _) hi.integrableOn (hg _ hu)
        (fun _ hw => hw.2.le)
    linarith [(abs_le.mp (htest U hu inter_subset_left hp)).1]
  have hlower : P ((ξ ⁻¹' S) ∩ {ω | Y ω < x - 2*ε}) = 0 := by
    let U := (ξ ⁻¹' S) ∩ {ω | Y ω < x - 2*ε}
    have hu : MeasurableSet[g] U := hs.inter (measurableSet_lt hy measurable_const)
    by_contra hp
    have hp' : 0 < P.real U := ENNReal.toReal_pos hp (measure_ne_top P _)
    have hh : (∫ ω in U, Y ω ∂P) / P.real U ≤ x - 2*ε := by
      apply (div_le_iff₀ hp').mpr
      rw [mul_comm,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on hi.integrableOn (integrable_const _) (hg _ hu)
        (fun _ hw => hw.2.le)
    linarith [(abs_le.mp (htest U hu inter_subset_left hp)).2]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hupper,
    measure_eq_zero_iff_ae_notMem.mp hlower] with ω hu hl' hω
  have h1 : Y ω ≤ x + 2*ε := le_of_not_gt fun h => hu ⟨hω,h⟩
  have h2 : x - 2*ε ≤ Y ω := le_of_not_gt fun h => hl' ⟨hω,h⟩
  change |x - Y ω| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Selection

universe v
theorem select_scalar (H : Set State → ℝ → Prop)
    (hb : ∀ S x, H S x → x ∈ Icc (0:ℝ) 1)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ S : ℕ → Set State, (∀ n, MeasurableSet (S n)) ∧
      (∀ μ, ∃ n, μ ∈ S n) ∧ ∀ n x y, H (S n) x → H (S n) y → x-y ≤ ε) :
    ∃ R : State → ℝ, Measurable R ∧ (∀ μ, R μ ∈ Icc 0 1) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : Ω → State} {L : Ω → ℝ}, Measurable ξ → Measurable L →
        (∀ ω, L ω ∈ Icc 0 1) →
        (∀ A S : Set State, MeasurableSet A → A ⊆ S → P (ξ ⁻¹' A) ≠ 0 →
          H S ((∫ ω in ξ ⁻¹' A, L ω ∂P)/P.real (ξ ⁻¹' A))) →
        ∀ A : Set State, MeasurableSet A →
          (∫ ω in ξ ⁻¹' A, L ω ∂P) = ∫ ω in ξ ⁻¹' A, R (ξ ω) ∂P := by
  classical
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have he (k) : 0 < ε k := by unfold ε; positivity
  choose S hm hc hd using fun k => ho (ε k) (he k)
  have hx (k n : ℕ) : ∃ x, x ∈ Icc (0:ℝ) 1 ∧ ∀ y, H (S k n) y → |x-y| ≤ ε k := by
    by_cases h : ∃ x, H (S k n) x
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,hb _ _ hx,fun y hy => abs_le.mpr
        ⟨by linarith [hd k n y x hy hx],hd k n x y hx hy⟩⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun y hy => (h ⟨y,hy⟩).elim⟩
  choose x hx hx' using hx
  let R (k : ℕ) (μ : State) := x k (Nat.find (hc k μ))
  have hr (k) : Measurable (R k) :=
    Measurable.of_discrete.comp (measurable_find (hc k) (hm k))
  have hr' (k μ) : R k μ ∈ Icc (0:ℝ) 1 := hx k _
  refine ⟨fun μ => limsup (fun k => R k μ) atTop,Measurable.limsup hr,?_,?_⟩
  · intro μ
    have hl : ∀ᶠ k in atTop, 0 ≤ R k μ := Eventually.of_forall fun k => (hr' k μ).1
    have hu : ∀ᶠ k in atTop, R k μ ≤ 1 := Eventually.of_forall fun k => (hr' k μ).2
    exact ⟨le_limsup_of_frequently_le hl.frequently (isBoundedUnder_of_eventually_le hu),
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hl) hu⟩
  intro Ω m P hp ξ L hξ hL hL' htest A hA
  have hi : Integrable L P := .of_bound hL.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hL' ω).1]; exact (hL' ω).2)
  let g := MeasurableSpace.comap ξ inferInstance
  let Y := P[L | g]
  let : MeasurableSpace Ω := m
  have hcell (k n) : ∀ᵐ ω ∂P, ξ ω ∈ S k n → |x k n - Y ω| ≤ 2 * ε k :=
    Selection.cell (hm k n) hξ hi (he k) (fun U hu hs hpos =>
      hx' k n _ (htest U _ hu hs hpos))
  have heq : ∀ᵐ ω ∂P, Y ω = limsup (fun k => R k (ξ ω)) atTop := by
    filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (hcell k)] with ω hw
    have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim' := hlim.const_mul 2
    rw [mul_zero] at hlim'
    have hbd (k) : |R k (ξ ω) - Y ω| ≤ 2 * ε k :=
      hw k _ (Nat.find_spec (hc k (ξ ω)))
    have ht : Tendsto (fun k => R k (ξ ω)) atTop (𝓝 (Y ω)) := by
      have hsub := tendsto_const_nhds (x:=Y ω) |>.sub hlim'
      have hadd := tendsto_const_nhds (x:=Y ω) |>.add hlim'
      rw [sub_zero] at hsub
      rw [add_zero] at hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub hadd
        (fun k => by linarith [(abs_le.mp (hbd k)).1])
        (fun k => by linarith [(abs_le.mp (hbd k)).2])
    exact ht.limsup_eq.symm
  have hA' : MeasurableSet[g] (ξ ⁻¹' A) := ⟨A,hA,rfl⟩
  exact (setIntegral_condExp hξ.comap_le hi hA').symm.trans
    (integral_congr_ae (ae_restrict_of_ae heq))

end Unified.Resolve
#print axioms Unified.Resolve.select_scalar
