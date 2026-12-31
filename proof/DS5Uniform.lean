import DS5Physical

/-! The heat, band, threshold, moment and lower-bound constants are
    chosen before the probability space, driver, regularization or start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss DS5.Mass DS5.Freeze
open Unified.Couple (whiteCode)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open SHEClosed.Conditional (Scheme)
open DS5.Peak (Maximal Ordinary from_clock)
open Group17.StableArray (Data fullArray fullArray_meas_filtered)
open scoped NNReal ENNReal Classical
namespace DS5.Uniform
open DS5.Results DS5.Peak
universe w
set_option maxHeartbeats 1700000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {γ q K L : ℝ}


variable {d H : ℝ}

theorem global_fields (hL : 0 < L) (hg : 0 < γ) (hq : 0 < q) (hk : 0 ≤ K) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m}, ∀ (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω),
      (∀ᵐ ω ∂P, g ω ∈ Local18.box L) → Paths.PredictableField F.predictable u →
      PoleReads P F g u γ q K → FieldBounds P F u q d H := by
  obtain ⟨c,C,hc,hcc,heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  refine ⟨c/8,ceiling C γ q K,by positivity,ceiling_nonneg (hc.trans_le hcc) hk _ _,?_⟩
  intro Ω m P hp' F g u hb hu ht
  refine poles_to_bounds hu ht hk hg.le hq hc hcc ?_
  filter_upwards [area_mem] with p hp
  filter_upwards [hb] with ω hw
  exact heat (g ω) hw p.1 hp.1 p.2 hp.2

theorem global_stable (a : Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hj : a.val*γ < q) (_hq : q < a.val) (hd : 0 < d) (hh : 0 ≤ H) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P], ∀ (D : MarkedPRM a P F) (u : Paths.Field Ω) (ξ : ℝ), 0 < ξ → ξ ≤ ξ₀ →
        Paths.PredictableField F.predictable u → FieldBounds P F u q d H →
        let S := actualMass D ε ξ γ u
        Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
        ∀ᵐ ω ∂P, c ≤ P[S | F 0] ω ∧ P[(fun x => (S x)^q) | F 0] ω ≤ C := by
  have ha : 0 < a.val := zero_lt_one.trans a.property.1
  have hg0 := (div_pos zero_lt_one ha).trans_le hg
  have hq : 1 < q := ((div_le_iff₀' ha).mp hg).trans_lt hj
  obtain ⟨R,hr,hR⟩ := choose_tail hq hd hh
  obtain ⟨ξ₀,h0,hξ⟩ := choose_xi hg0 hd
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [self_mem_nhdsWithin,small_band a (R:=R) hd] with ε he hsmall
  change 0 < ε at he
  refine ⟨he,rate a ε*d / factor a ε γ d R,ε^q*rate a ε*(1+H),
    div_pos (mul_pos (rate_pos a he) hd) (pos_factor a he hd hr γ),
    mul_pos (mul_pos (rpow_pos_of_pos he _) (rate_pos a he)) (add_pos_of_pos_of_nonneg
      zero_lt_one hh),?_⟩
  intro Ω m P hp' F hcomp D u ξ hpos hle hu hb
  exact stable_bounds D he hpos hg0 hg' hq hd hr (hξ ξ hpos hle) hsmall hR hu hb

theorem global_clock (hL : 0 < L) (hg : 0 < γ) (hq : 1 < q) (hk : 0 ≤ K) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} {Ξ : Type} [MeasurableSpace Ξ], ∀ (Z : Ω → Ξ) (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (g : Ω → FiniteMeasure ℝ),
        Measurable Z → Indep (F 0) (MeasurableSpace.comap Z inferInstance) P →
        Measurable (fld V) → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Ordinary P F Z V L γ q K → FieldBounds P F (rule V g Z) q d H := by
  obtain ⟨d,H,hd,hh,h⟩ := global_fields.{w} hL hg (zero_lt_one.trans hq) hk
  refine ⟨d,H,hd,hh,?_⟩
  intro Ω m P hp' F Ξ mΞ Z V g mz hi mv mg hb he
  refine conditional_field mg mz hi mv hq ?_
  filter_upwards [hb] with ω hw
  obtain ⟨Y,ma,hc,hl,hu,hk'⟩ := he (g ω) hw
  exact h (fun _ => g ω) _ (ae_of_all _ fun _ => hw) hu (peaks_to_poles ma hc hl hu hk' hq.le hk)


theorem stable_all (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K)
    (clock : ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], MarkedClock a P F γ q K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (V : Paths.Field (FiniteMeasure ℝ × Data .all)) (ξ : ℝ),
      ∀ (hp : 0 < ξ) (A : Set ℝ) (ha : OrdConnected A) (hb : Bornology.IsBounded A),
      spaceBox ⊆ A → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
      Measurable (fld V) →
      let u := rule V g (fullArray D .all)
      Paths.PredictableField F.predictable u →
      (∀ x ∈ Local18.box L, ∃ Y, MarkedPath D (active a ξ hp A ha hb) γ x Y
        (rule V (fun _ => x) (fullArray D .all))) →
      let S := marked D ε ξ γ u
      Measurable S ∧ (∀ ω, IsFiniteMeasure (S ω)) ∧
      Bounds P F q c C (fun ω => (S ω).real B) ∧
      (∀ᵐ ω ∂P, let p := First.site D (markBox a ε) ω;
        S ω = if p.2.2 ∈ DS5.Marks.band ε ∧ DS5.Marks.cdf a ε p.2.2 < 1/2 then
          ENNReal.ofReal (Edited.coeff A ξ γ p.2.1 (u p.1 ω p.2.1) *
            (DS5.Marks.raiseMark a ε p.2.2 - p.2.2)) • Measure.dirac (p.1,p.2.1)
        else 0) := by
  have ha := zero_lt_one.trans a.property.1
  have hγ := (div_pos zero_lt_one ha).trans_le hg
  have hq' : 1 < q := ((div_le_iff₀' ha).mp hg).trans_lt hj
  obtain ⟨d,H,hd,hh,field⟩ := global_clock.{w} hL hγ hq' hk
  obtain ⟨ξ₀,h0,r⟩ := global_stable.{w} a hg hg' hj hq hd hh
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [r] with ε he
  obtain ⟨he,c,C,hc,hC,k⟩ := he
  refine ⟨he,c,C,hc,hC,?_⟩
  intro Ω m P hp' F hcomp hright D g V ξ hp A ha' hA hsub hl mg hb mv u hu strong
  have ht : Ordinary P F (fullArray D .all) V L γ q K := by
    intro x hx
    obtain ⟨Y,r⟩ := strong x hx
    exact ⟨Y,r.data.adapted,r.data.cadlag,r.data.leftDensity,r.data.predictable,
      clock D ξ hp A ha' hA x Y _ r⟩
  have h := field (P:=P) (F:=F) (fullArray D .all) V g (fullArray_meas_filtered D .all)
    (stable_input D) mv mg hb ht
  exact ⟨marked_meas D ε ξ γ hu,marked_finite D ε ξ γ u,
    bounds_congr (marked_mass D u he hp.le hγ.le hg'.le) (k D u ξ hp hl hu h),
    marked_formula D ε ξ γ hsub u⟩

theorem gaussian_all (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K)
    (clock : ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], WhiteClock P F γ q K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (V : Paths.Field Starting) (ξ : ℝ),
        ∀ hp : 0 < ξ, ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld V) →
        let u := fun t ω y => V t (g ω,whiteCode W ω) y
        let v := fun t ω y => V t (g ω,shiftedCode W ω) y
        Paths.PredictableField F.predictable u → (∀ x ∈ Local18.box L, ∃ Y,
          WhitePath W (everywhere ξ hp) γ x Y (rule V (fun _ => x) (whiteCode W))) →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  have hγ : 0 < γ := by linarith
  have hq' : 1 < q := by linarith
  obtain ⟨d,H,hd,hh,field⟩ := global_clock.{w} hL hγ hq' hk
  obtain ⟨R,hr,hR⟩ := choose_tail hq' hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro Ω m P hp' F hcomp hright W g V ξ hp hl mg hb mV u v hu strong ho
  have ht : Ordinary P F (whiteCode W) V L γ q K := by
    intro x hx
    obtain ⟨Y,r⟩ := strong x hx
    exact ⟨Y,r.data.adapted,r.data.cadlag,r.data.leftDensity,r.data.predictable,
      clock W ξ hp x Y _ r⟩
  have mw : Measurable (whiteCode W) := code_meas.comp (val_meas W)
  have f := field (P:=P) (F:=F) (whiteCode W) V g mw (white_input W) mV mg hb ht
  let U := coded V
  have hm : Measurable (fld U) := coded_meas mV
  have e : readOn U (changed W g) = v := by
    funext t ω y
    change V t (g ω,readCode (plus W ω)) y = _
    rw [shifted_code]
  dsimp only
  rw [← e] at ho ⊢
  obtain ⟨i,j,h⟩ := upper_white W mg hm hp.le hγ hg' hq' hu f
  have hlower := lower_white W mg hm hp.le hγ hg' hq' hd hr (hξ _ hp hl) hR hu f ho i
  have mv : Measurable (fld (readOn U (changed W g))) :=
    hm.comp (((changed_meas W mg).comp measurable_fst).prodMk measurable_snd)
  refine ⟨white_meas ξ γ mv,?_,bounds_congr (Filter.EventuallyEq.of_eq (white_mass hp.le hγ.le hg'.le mv))
    ⟨i,j,hlower.and h⟩⟩
  have ib := b_int hp.le hγ.le hg'.le hu f.first_int
  have ip := transfer_ae W mg (p:=fun x => Integrable (fun p => b ξ γ U (x,p)) area)
    (integrable_event ξ γ hm) ib.prod_right_ae
  filter_upwards [ip] with ω hi
  exact finite_white ξ γ ω hi

#print axioms global_fields
#print axioms global_stable
#print axioms global_clock
#print axioms stable_all
#print axioms gaussian_all
end DS5.Uniform
