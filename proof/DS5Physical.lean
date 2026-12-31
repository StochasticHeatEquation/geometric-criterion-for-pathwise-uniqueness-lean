import DS5Clock

/-! The source moment estimates on actual regularized paths. The sole
    stochastic estimate used is the uniform deterministic backward maximal
    estimate at the physical pole. The bridge is deduced, including jumps. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss DS5.Mass DS5.Freeze
open Unified.Couple (whiteCode)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open SHEClosed.Conditional (Scheme)
open DS5.Peak (Maximal Ordinary from_clock)
open Group17.StableArray (Data fullArray fullArray_meas_filtered)
open scoped NNReal ENNReal Classical
namespace DS5.Results
set_option maxHeartbeats 520000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {γ q K L : ℝ}

def active (a : Index) (ξ : ℝ) (hp : 0 < ξ) (A : Set ℝ) (ha : OrdConnected A)
    (hb : Bornology.IsBounded A) : Scheme a.val :=
  .regularized ξ hp A ha (fun _ => hb) (fun h => False.elim (a.property.2.ne h))

def everywhere (ξ : ℝ) (hp : 0 < ξ) : Scheme 2 :=
  .regularized ξ hp univ ordConnected_univ (fun h => False.elim (lt_irrefl _ h)) (fun _ => rfl)

def MarkedClock (a : Index) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (γ q K : ℝ) : Prop :=
  ∀ (D : MarkedPRM a P F) (ξ : ℝ) (hp : 0 < ξ) (A : Set ℝ)
    (ha : OrdConnected A) (hb : Bornology.IsBounded A)
    (x : FiniteMeasure ℝ) (Y : Paths.Process Ω) (u : Paths.Field Ω),
    MarkedPath D (active a ξ hp A ha hb) γ x Y u → Maximal P F x Y γ q K

def WhiteClock (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (γ q K : ℝ) : Prop :=
  ∀ (W : WhiteNoise P F) (ξ : ℝ) (hp : 0 < ξ) (x : FiniteMeasure ℝ)
    (Y : Paths.Process Ω) (u : Paths.Field Ω),
    WhitePath W (everywhere ξ hp) γ x Y u → Maximal P F x Y γ q K

theorem stable_equation [F.IsComplete P] (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K)
    (clock : MarkedClock a P F γ q K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (V : Paths.Field (FiniteMeasure ℝ × Data .all)) (ξ : ℝ),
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
  obtain ⟨d,H,hd,hh,field⟩ := from_clock (P:=P) (F:=F) (Ξ:=Data .all) hL hγ hq' hk
  obtain ⟨ξ₀,h0,r⟩ := stable_uniform (P:=P) (F:=F) a hg hg' hj hq hd hh
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [r] with ε he
  obtain ⟨he,c,C,hc,hC,k⟩ := he
  refine ⟨he,c,C,hc,hC,?_⟩
  intro D g V ξ hp A ha' hA hsub hl mg hb mv u hu strong
  have ht : Ordinary P F (fullArray D .all) V L γ q K := by
    intro x hx
    obtain ⟨Y,r⟩ := strong x hx
    exact ⟨Y,r.data.adapted,r.data.cadlag,r.data.leftDensity,r.data.predictable,
      clock D ξ hp A ha' hA x Y _ r⟩
  have h := field (fullArray D .all) V g (fullArray_meas_filtered D .all)
    (stable_input D) mv mg hb ht
  exact ⟨marked_meas D ε ξ γ hu,marked_finite D ε ξ γ u,
    bounds_congr (marked_mass D u he hp.le hγ.le hg'.le) (k D u ξ hp hl hu h),
    marked_formula D ε ξ γ hsub u⟩

theorem gaussian_equation [F.IsComplete P] [F.IsRightContinuous] (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K)
    (clock : WhiteClock P F γ q K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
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
  obtain ⟨d,H,hd,hh,field⟩ := from_clock (P:=P) (F:=F) (Ξ:=Code) hL hγ hq' hk
  obtain ⟨R,hr,hR⟩ := choose_tail hq' hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro W g V ξ hp hl mg hb mV u v hu strong ho
  have ht : Ordinary P F (whiteCode W) V L γ q K := by
    intro x hx
    obtain ⟨Y,r⟩ := strong x hx
    exact ⟨Y,r.data.adapted,r.data.cadlag,r.data.leftDensity,r.data.predictable,
      clock W ξ hp x Y _ r⟩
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

#print axioms stable_equation
#print axioms gaussian_equation
end DS5.Results
