import Unified.ManyLog.Transfer
import Unified.RenewDensity
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The two bracket integrability facts on actual paths. Joint versions
are used only for measurability. The expectation uses the original law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped ENNReal NNReal
namespace Unified.ManyLog
universe u₁
variable {α γ : ℝ}

section
variable {Z : Type*} [MeasurableSpace Z] {μ : Z → FiniteMeasure ℝ} {x : Z → ℝ}

/-- The kernel need not have bounded total masses. Localize on their
integer sublevels and use eventual equality pointwise. -/
theorem moving_integral (hμ : Measurable μ) {f : Z → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z => ∫ y, f z y ∂(μ z).toMeasure) := by
  classical
  let S := fun n : ℕ => {z : Z | (μ z).toMeasure univ ≤ (n:ℝ≥0∞)}
  have hm : Measurable (fun z => (μ z).toMeasure) := measurable_subtypeVal.comp hμ
  have hS (n) : MeasurableSet (S n) :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  let κ : ℕ → Kernel Z ℝ := fun n =>
    ⟨(S n).indicator (fun z => (μ z).toMeasure),hm.indicator (hS n)⟩
  have hκ (n : ℕ) : IsFiniteKernel (κ n) := by
    refine ⟨(n:ℝ≥0∞),ENNReal.natCast_lt_top n,?_⟩
    intro z
    change ((S n).indicator (fun z => (μ z).toMeasure) z) univ ≤ _
    by_cases hz : z ∈ S n
    · rw [indicator_of_mem hz]
      exact hz
    simp [indicator_of_notMem hz]
  refine measurable_of_tendsto_metrizable
    (f:=fun n z => ∫ y, f z y ∂κ n z) (fun n => ?_) (tendsto_pi_nhds.mpr fun z => ?_)
  · let _ := hκ n
    exact (hf.stronglyMeasurable.integral_kernel_prod_right (κ:=κ n)).measurable
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_gt ((μ z).toMeasure univ).toReal
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : z ∈ S n := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.natCast_ne_top n)).mp
      rw [ENNReal.toReal_natCast]
      exact hN.le.trans (Nat.cast_le.mpr hn)
    have h : κ n z = (μ z).toMeasure := indicator_of_mem hz (fun z => (μ z).toMeasure)
    rw [h]

theorem moving_heat (hμ : Measurable μ) (hx : Measurable x) {s : ℝ} (hs : 0 < s) :
    Measurable (fun z => heat (μ z) s (x z)) :=
  moving_integral hμ ((continuous_heatKernel hs).measurable.comp
    ((hx.comp measurable_fst).sub measurable_snd))

theorem moving_ball (hμ : Measurable μ) (hx : Measurable x) (r : ℝ) :
    Measurable (fun z => ball (μ z) (x z) r) := by
  let S := fun z => Ioo (x z-r) (x z+r)
  have h : Measurable (Function.uncurry (fun z => (S z).indicator (1:ℝ → ℝ))) := by
    let B : Set (Z × ℝ) := {p | p.2 ∈ S p.1}
    have hb : MeasurableSet B :=
      (measurableSet_lt ((hx.comp measurable_fst).sub measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hx.comp measurable_fst).add measurable_const))
    exact measurable_const.indicator hb
  have hh := moving_integral hμ h
  simp only [S,integral_indicator_one measurableSet_Ioo] at hh
  exact hh
end

def Visible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℝ → ℝ → Set Ω) :=
  ∃ B : Set ((ℝ × ℝ) × Ω), MeasurableSet B ∧
    ∀ᵐ ω ∂P, ∀ t x, ω ∈ A t x ↔ ((t,x),ω) ∈ B

theorem Visible.inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℝ → ℝ → Set Ω} (ha : Visible P A) (hb : Visible P B) :
    Visible P (fun t x => A t x ∩ B t x) := by
  obtain ⟨U,hU,e⟩ := ha
  obtain ⟨V,hV,f⟩ := hb
  refine ⟨U ∩ V,hU.inter hV,?_⟩
  filter_upwards [e,f] with ω he hf t x
  exact and_congr (he t x) (hf t x)

theorem slab_of_bounded {f : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hb : ∀ t x, ‖f t x‖ ≤ 1) : SlabInt f := by
  constructor
  · intro t _
    refine (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_ne_top).mono'
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    exact ae_of_all _ (hb t)
  · refine (integrableOn_const (C:=(4:ℝ)) isCompact_Icc.measure_ne_top).mono'
      (hm.stronglyMeasurable.integral_prod_right'
        (ν:=volume.restrict (Icc (-2:ℝ) 2))).aestronglyMeasurable ?_
    refine ae_of_all _ (fun t => ?_)
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (fun x _ => hb t x)).trans ?_
    rw [Real.volume_real_Icc]
    norm_num


namespace Pair
variable (p : Pair.{u₁} α γ) (d : Data α γ)

theorem read_version (s : ℝ → ℝ) (hs : Measurable s) (X : Paths.Process p.Ω)
    (hm : Measurable (Function.uncurry X)) :
    Measurable (fun z : (ℝ × ℝ) × p.Ω => X (s z.1.1).toNNReal z.2) :=
  hm.comp ((measurable_real_toNNReal.comp (hs.comp (measurable_fst.comp measurable_fst))).prodMk
    measurable_snd)

theorem pi_version (s : ℝ → ℝ) (hs : Measurable s) (r : ℝ)
    (ha : Local16.RootAux.Admissible α γ) :
    ∃ f : (ℝ × ℝ) × p.Ω → ℝ, Measurable f ∧
    ∀ᵐ ω ∂p.P, ∀ t x, p.piBall (s t) x r ω = f ((t,x),ω) := by
  obtain ⟨X,hx,ex⟩ := Unified.Shift.path_version
    (fun t => ((Ordinary.weak p.upper).adapted t).mono (p.F.le _) le_rfl)
    (Ordinary.weak p.upper).cadlag
  obtain ⟨Y,hy,ey⟩ := Unified.Shift.path_version
    (fun t => ((Ordinary.weak p.lower).adapted t).mono (p.F.le _) le_rfl)
    (Ordinary.weak p.lower).cadlag
  have mx := p.read_version s hs X hx
  have my := p.read_version s hs Y hy
  have m : Measurable (fun μ : FiniteMeasure ℝ => (μ.mass:ℝ)) :=
    by
      have h : Measurable (fun μ : FiniteMeasure ℝ => μ.toMeasure univ) :=
        (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtypeVal
      simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  have ma : Measurable (fun z : (ℝ × ℝ) × p.Ω => z.1.2) := measurable_snd.comp measurable_fst
  refine ⟨_,((moving_ball mx ma r).sub (moving_ball my ma r)).div
    ((m.comp mx).sub (m.comp my)),?_⟩
  filter_upwards [ex,ey,p.order_all ha] with ω he hf ho t x
  simp only [Pi.div_apply,Pi.sub_apply,Function.comp_apply,← he,← hf]
  unfold piBall Ordinary.gap Local16.gapState ball M Local16.massDifference
  simp only [measureReal_def]
  erw [Measure.sub_apply measurableSet_Ioo (ho (s t).toNNReal),
    ENNReal.toReal_sub_of_le (ho _ _) (measure_ne_top _ _)]

theorem visible_slab (s : ℝ → ℝ) (hs : Measurable s) (r : ℝ)
    (ha : Local16.RootAux.Admissible α γ)
    {A : ℝ → ℝ → Set p.Ω} (hA : Visible p.P A) :
    SlabInt (fun t x => ∫ ω, (A t x).indicator (p.piBall (s t) x r) ω ∂p.Q) := by
  let _ := p.law_probability ha
  obtain ⟨B,hB,he⟩ := hA
  obtain ⟨f,hf,eq⟩ := p.pi_version s hs r ha
  have ac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  apply slab_of_bounded
  · have hF := (hf.indicator hB).stronglyMeasurable.integral_prod_right' (ν:=p.Q)
    convert hF.measurable using 1
    funext ⟨t,x⟩
    symm
    apply integral_congr_ae
    filter_upwards [he.filter_mono ac.ae_le,eq.filter_mono ac.ae_le] with ω hh e
    by_cases hw : ω ∈ A t x
    · exact ((indicator_of_mem ((hh t x).mp hw) f).trans (e t x).symm).trans
        (indicator_of_mem hw _).symm
    rw [indicator_of_notMem (mt (hh t x).mpr hw),indicator_of_notMem hw]
  · intro t x
    have h : ∀ᵐ ω ∂p.Q, ‖(A t x).indicator (p.piBall (s t) x r) ω‖ ≤ (1:ℝ) := by
      filter_upwards [p.pi_bounds ha (s t) x r] with ω hω
      by_cases hw : ω ∈ A t x
      · rw [indicator_of_mem hw,Real.norm_of_nonneg hω.1]
        exact hω.2
      simp [hw]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h
end Pair


namespace Windows
variable (w : Windows) (d : Data α γ) (p : Pair.{u₁} α γ)

theorem s_meas (i : ℕ) : Measurable (w.s₁ i) := by unfold s₁ s₀; fun_prop
theorem time_meas (i l : ℕ) : Measurable (w.time d i l) := by
  unfold time s₁ s₀; fun_prop

theorem E_visible (i : ℕ) : Visible p.P (w.E p i) := by
  obtain ⟨Y,hy,ey⟩ := Unified.Shift.path_version
    (fun t => ((Ordinary.weak p.lower).adapted t).mono (p.F.le _) le_rfl)
    (Ordinary.weak p.lower).cadlag
  have my := p.read_version _ (w.s_meas i) Y hy
  have ma : Measurable (fun z : (ℝ × ℝ) × p.Ω => z.1.2) := measurable_snd.comp measurable_fst
  have hh := mul_pos (by linarith [w.H_large] : 0 < w.H) (w.u_pos i)
  refine ⟨_,(measurableSet_le (moving_heat my ma hh)
    (measurable_const (a:=w.C₀*(w.u i)^Local17.Physical.powerIndex α γ))).inter
    (measurableSet_le (measurable_const (a:=w.c₀*w.massUnit α γ i))
      (moving_ball my ma (w.r i))),?_⟩
  filter_upwards [ey] with ω he t x
  simp only [E,Ordinary.lowerAt,mem_ofPred_eq,mem_inter_iff,he]

theorem G_visible (i l : ℕ) : Visible p.P (w.G d p i l) := by
  obtain ⟨Y,hy,ey⟩ := Unified.Shift.path_version
    (fun t => ((Ordinary.weak p.lower).adapted t).mono (p.F.le _) le_rfl)
    (Ordinary.weak p.lower).cadlag
  have my := p.read_version _ (w.time_meas d i l) Y hy
  have ma : Measurable (fun z : (ℝ × ℝ) × p.Ω => z.1.2) := measurable_snd.comp measurable_fst
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) (w.u_pos i)
  refine ⟨_,(measurableSet_le (moving_ball my ma (w.R*w.r i))
    (measurable_const (a:=w.C₁*w.η d i))).inter
    (measurableSet_le (moving_heat my ma hh)
      (measurable_const (a:=w.C₁*(w.u i)^Local17.Physical.powerIndex α γ))),?_⟩
  filter_upwards [ey] with ω he t x
  simp only [G,Ordinary.lowerAt,mem_ofPred_eq,mem_inter_iff,he]

include d in
theorem first_int (i : ℕ) : SlabInt (fun t x => ∫ ω, w.firstAt p i t x ω ∂p.Q) :=
  p.visible_slab _ (w.s_meas i) _ d.admissible (w.E_visible p i)

theorem sample_int (i l : ℕ) : SlabInt (fun t x => ∫ ω, w.S d p i l t x ω ∂p.Q) :=
  p.visible_slab _ (w.time_meas d i l) _ d.admissible
    ((w.E_visible p i).inter (w.G_visible d p i l))

end Windows

end Unified.ManyLog