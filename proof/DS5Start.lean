import DS5Input

/-! Local source moments with a random known start. The ordinary solution
    bridge and clock are used exclusively with deterministic starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss DS5.Mass DS5.Freeze
open Unified.Couple (whiteCode)
open Group17.StableArray (Data fullArray fullArray_meas_filtered)
open scoped NNReal ENNReal
namespace DS5.Results
set_option maxHeartbeats 520000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {γ q K L : ℝ}

theorem stable_start [F.IsComplete P] (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (V : Paths.Field (FiniteMeasure ℝ × Data .all)) (ξ : ℝ),
      0 < ξ → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
      Measurable (fld V) →
      let u := rule V g (fullArray D .all)
      Paths.PredictableField F.predictable u →
      Deterministic P F (fullArray D .all) V L γ q K →
      let S := marked D ε ξ γ u
      Measurable S ∧ (∀ ω, IsFiniteMeasure (S ω)) ∧
      Bounds P F q c C (fun ω => (S ω).real B) := by
  have ha := zero_lt_one.trans a.property.1
  have hγ := (div_pos zero_lt_one ha).trans_le hg
  have hq' : 1 < q := ((div_le_iff₀' ha).mp hg).trans_lt hj
  obtain ⟨d,H,hd,hh,field⟩ := random_fields (P:=P) (F:=F) (Ξ:=Data .all) hL hγ hq' hk
  obtain ⟨ξ₀,h0,r⟩ := stable_uniform (P:=P) (F:=F) a hg hg' hj hq hd hh
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [r] with ε he
  obtain ⟨he,c,C,hc,hC,k⟩ := he
  refine ⟨he,c,C,hc,hC,?_⟩
  intro D g V ξ hp hl mg hb mv u hu ht
  have h := field (fullArray D .all) V g (fullArray_meas_filtered D .all)
    (stable_input D) mv mg hb ht
  exact ⟨marked_meas D ε ξ γ hu,marked_finite D ε ξ γ u,
    bounds_congr (marked_mass D u he hp.le hγ.le hg'.le) (k D u ξ hp hl hu h)⟩

theorem gaussian_start (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (V : Paths.Field Starting) (ξ : ℝ),
        0 < ξ → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld V) →
        let u := fun t ω y => V t (g ω,whiteCode W ω) y
        let v := fun t ω y => V t (g ω,shiftedCode W ω) y
        Paths.PredictableField F.predictable u → Deterministic P F (whiteCode W) V L γ q K →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  have hγ : 0 < γ := by linarith
  have hq' : 1 < q := by linarith
  obtain ⟨d,H,hd,hh,field⟩ := random_fields (P:=P) (F:=F) (Ξ:=Code) hL hγ hq' hk
  obtain ⟨R,hr,hR⟩ := choose_tail hq' hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro W g V ξ hp hl mg hb mV u v hu ht ho
  have mw : Measurable (whiteCode W) := code_meas.comp (val_meas W)
  have f := field (whiteCode W) V g mw (white_input W) mV mg hb ht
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

#print axioms stable_start
#print axioms gaussian_start
end DS5.Results
