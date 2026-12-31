import DS5TrialRun

/-! On the original canonical input law one needs only the identity
    for bounded measurable input tests. In particular the cut probability
    is never divided out and the uniform bound has no label dependence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}

def TestDensity (P : Measure Ω) (S : Set Ω) (θ : Ω → Ω) (L : ℝ≥0) : Prop :=
  ∃ g : Ω → ℝ, Measurable g ∧ (∀ᵐ x ∂P, g x ∈ Icc 0 (L:ℝ)) ∧
    ∀ f : Ω → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ x in S, f (θ x) ∂P) = ∫ x, g x * f x ∂P

theorem dominate (h : TestDensity P S θ L) (mθ : Measurable θ) :
    (P.restrict S).map θ ≤ (L:ℝ≥0∞) • P := by
  obtain ⟨g,mg,hg,test⟩ := h
  refine Measure.le_iff.mpr fun B mb => ?_
  let f := B.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mb
  have bf : ∀ x, |f x| ≤ 1 := fun x => by
    by_cases h : x ∈ B <;> simp [f,h]
  have ig : Integrable g P := Integrable.mono' (integrable_const (L:ℝ))
    mg.aestronglyMeasurable (hg.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  have lim : (∫ x, g x * f x ∂P) ≤ (L:ℝ) * P.real B := by
    have move : (fun x => g x * f x) = B.indicator g := by
      funext x
      by_cases h : x ∈ B <;> simp [f,h]
    rw [move,integral_indicator mb]
    have le := setIntegral_mono_ae_restrict ig.integrableOn
      (integrable_const (μ:=P) (L:ℝ)).integrableOn
      (ae_restrict_of_ae (s:=B) (hg.mono fun x hx => hx.2))
    simpa [setIntegral_const,mul_comm] using le
  have eq := test f mf bf
  rw [← integral_map mθ.aemeasurable mf.aestronglyMeasurable] at eq
  have bnd : ((P.restrict S).map θ).real B ≤ (L:ℝ) * P.real B := by
    simpa [f,integral_indicator mb] using eq.trans_le lim
  simpa [ENNReal.ofReal_mul L.coe_nonneg,smul_apply] using ENNReal.ofReal_le_ofReal bnd

def Rectangle (z : Stage.{u,w} q H a β K A D hq hk)
    (T : labels z.h → z.Ω → z.Ω) (L : ℝ≥0) (m₀ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  (∀ e, let p := z.d true e
        TestDensity z.P p.cut (T e) L ∧
        (z.d false e).w =ᵐ[z.P] p.w ∧ (∀ᵐ x ∂z.P.restrict p.cut, p.w (T e x) = p.w x)) ∧
    m₀ ≤ ∫ x, ∑ e, (z.d true e).w x ∂z.P

theorem available_of_tests (run : CutRun z μ Y T₀ α γ ξ R k b c C c₂ p₀)
    (r : Rectangle z T₀ L m₀) : Available z T₀ L m₀ := by
  letI := z.m
  letI := z.pr
  refine ⟨fun i => ?_,r.2⟩
  exact ⟨dominate (r.1 i).1 (map_of_run run i),(r.1 i).2.1,(r.1 i).2.2⟩

#print axioms dominate
#print axioms available_of_tests
end DS5.Grid
