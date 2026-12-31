import DS5MassLaw
import DS5Conditional
import DS5ShiftLaw

/-! Conditional moments of S(B) for both original source measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss
open scoped NNReal ENNReal Classical
namespace DS5.Mass
set_option maxHeartbeats 2900000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {ε ξ γ q K L : ℝ}

theorem marked_formula (D : MarkedPRM a P F) (ε ξ γ : ℝ)
    {A : Set ℝ} (ha : spaceBox ⊆ A) (u : Paths.Field Ω) :
    ∀ᵐ ω ∂P, let p := First.site D (markBox a ε) ω;
      marked D ε ξ γ u ω =
        if p.2.2 ∈ DS5.Marks.band ε ∧ DS5.Marks.cdf a ε p.2.2 < 1 / 2 then
          ENNReal.ofReal (Edited.coeff A ξ γ p.2.1 (u p.1 ω p.2.1) *
            (DS5.Marks.raiseMark a ε p.2.2 - p.2.2)) • Measure.dirac (p.1,p.2.1)
        else 0 := by
  classical
  let V := markBox a ε
  filter_upwards [First.first_at D V] with ω h
  dsimp only
  let p := First.site D V ω
  rw [marked,mass_formula]
  by_cases hp : ω ∈ First.present D V
  · have hy : p.2.1 ∈ A := ha (h hp).1.1.1.2.1
    have hz : p.2.2 ∈ DS5.Marks.band ε := (h hp).1.1.1.2.2
    by_cases hl : DS5.Marks.cdf a ε p.2.2 < 1 / 2
    · rw [firstSource,if_pos (show ω ∈ First.present D V ∧ DS5.Marks.cdf a ε p.2.2 < 1/2
        from ⟨hp,hl⟩),if_pos (And.intro hz hl),amp_eq hy]
      rfl
    · have hn : ¬(ω ∈ First.present D V ∧ DS5.Marks.cdf a ε p.2.2 < 1/2) := fun x => hl x.2
      have hn' : ¬(p.2.2 ∈ DS5.Marks.band ε ∧ DS5.Marks.cdf a ε p.2.2 < 1/2) := fun x => hl x.2
      rw [firstSource,if_neg hn,if_neg hn',ENNReal.ofReal_zero,zero_smul]
  · have hz : D.N ω V.carrier = 0 := not_ne_iff.mp hp
    have hm : p.2.2 = 0 := by simp only [p,First.site,First.empty hz]
    have hn : ¬(ω ∈ First.present D V ∧ DS5.Marks.cdf a ε p.2.2 < 1/2) := fun x => hp x.1
    have hn' : ¬(p.2.2 ∈ DS5.Marks.band ε ∧ DS5.Marks.cdf a ε p.2.2 < 1/2) := by
      intro x
      have h1 : 1 ≤ p.2.2 := x.1.1
      linarith
    rw [firstSource,if_neg hn,if_neg hn',ENNReal.ofReal_zero,zero_smul]

theorem stable_moments [F.IsComplete P] (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω) (ξ : ℝ),
      0 < ξ → ξ ≤ ξ₀ → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
      Paths.PredictableField F.predictable u → PoleReads P F g u γ q K →
      let S := marked D ε ξ γ u
      Measurable S ∧ (∀ ω, IsFiniteMeasure (S ω)) ∧
      Bounds P F q c C (fun ω => (S ω).real B) := by
  have hγ := (div_pos zero_lt_one (zero_lt_one.trans a.property.1)).trans_le hg
  obtain ⟨ξ₀,h0,h⟩ := stable_from_poles (P:=P) (F:=F) a hL hg hg' hj hq hk
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨he,c,C,hc,hC,r⟩ := he
  refine ⟨he,c,C,hc,hC,?_⟩
  intro D g u ξ hp hl hb hu ht
  exact ⟨marked_meas D ε ξ γ hu,marked_finite D ε ξ γ u,
    bounds_congr (marked_mass D u he hp.le hγ.le hg'.le) (r D g u ξ hp hl hb hu ht)⟩

theorem white_moments (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (_hq : q < 2) (hk : 0 ≤ K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (U : Paths.Field (FiniteMeasure ℝ × ArrayW)) (ξ : ℝ),
        0 < ξ → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld U) →
        let u := readOn U (original W g)
        let v := readOn U (changed W g)
        Paths.PredictableField F.predictable u → PoleReads P F g u γ q K →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  have hγ : 0 < γ := by linarith
  have hq : 1 < q := by linarith
  obtain ⟨d,H,hd,hh,field⟩ := uniform_fields (P:=P) (F:=F) hL hγ (zero_lt_one.trans hq) hk
  obtain ⟨R,hr,hR⟩ := choose_tail hq hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro W g U ξ hp hl mg hb hm u v hu ht ho
  have f := field g u hb hu ht
  obtain ⟨i,j,h⟩ := upper_white W mg hm hp.le hγ hg' hq hu f
  have hlower := lower_white W mg hm hp.le hγ hg' hq hd hr (hξ _ hp hl) hR hu f ho i
  have mv : Measurable (fld v) :=
    hm.comp (((changed_meas W mg).comp measurable_fst).prodMk measurable_snd)
  refine ⟨white_meas ξ γ mv,?_,bounds_congr (Filter.EventuallyEq.of_eq (white_mass hp.le hγ.le hg'.le mv))
    ⟨i,j,hlower.and h⟩⟩
  have ib := b_int hp.le hγ.le hg'.le hu f.first_int
  have ip := transfer_ae W mg (p:=fun x => Integrable (fun p => b ξ γ U (x,p)) area)
    (integrable_event ξ γ hm) ib.prod_right_ae
  filter_upwards [ip] with ω hi
  exact finite_white ξ γ ω hi

#print axioms marked_formula
#print axioms stable_moments
#print axioms white_moments
end DS5.Mass
