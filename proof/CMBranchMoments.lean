import CMImageProbability

/-! Probability of a successful branch from normalized mass and raw
fourth moment estimates. M and J may already be localized to w > 0.
H denotes the heat-profile failure event. Only q > 1 is used, so the
endpoint alpha * gamma = 1 entails no loss. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

def good (M J : WhiteData → ℝ) (H : Set WhiteData) (δ A B : ℝ) : Set WhiteData :=
  {a | δ ≤ M a ∧ M a ≤ A ∧ J a ≤ B ∧ a ∉ H}

theorem good_meas {m : MeasurableSpace WhiteData}
    {M J : WhiteData → ℝ} {H : Set WhiteData}
    (hm : Measurable[m] M) (hj : Measurable[m] J) (hh : MeasurableSet[m] H)
    (δ A B : ℝ) : MeasurableSet[m] (good M J H δ A B) :=
  (measurableSet_le measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
    ((measurableSet_le hj measurable_const).inter hh.compl))

theorem success_constants {c K q : ℝ} (hc : 0 < c) (hk : 0 ≤ K) (hq : 1 < q) :
    ∃ δ A B ε p : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < ε ∧ 0 < p ∧
      δ + (A^(q-1))⁻¹ * K + A/B*K + A*ε + A*p ≤ c := by
  let d := 8*(K+1)/c
  have hd : 0 < d := by unfold d; positivity
  let A := d ^ (q-1)⁻¹
  have ha : 0 < A := Real.rpow_pos_of_pos hd _
  have hx : A^(q-1) = d := Real.rpow_inv_rpow hd.le (by linarith)
  have hy : d⁻¹*K ≤ c/8 := by
    rw [inv_mul_le_iff₀ hd]
    unfold d
    field_simp
    linarith
  refine ⟨c/4,A,A*d,c/(8*A),c/(4*A),by positivity,ha,by positivity,by positivity,
    by positivity,?_⟩
  rw [hx,show A/(A*d) = d⁻¹ by field_simp,show A*(c/(8*A)) = c/8 by field_simp,
    show A*(c/(4*A)) = c/4 by field_simp]
  linarith

theorem success_majorant {M J : WhiteData → ℝ} {H : Set WhiteData}
    {δ A B q : ℝ} (hd : 0 < δ) (ha : 0 < A) (hb : 0 < B) (hq : 1 < q)
    (a : WhiteData) (hm : 0 ≤ M a) (hj : 0 ≤ J a) :
    M a ≤ δ + (A^(q-1))⁻¹ * (M a)^q + A/B*J a +
      A * H.indicator (fun _ => (1:ℝ)) a +
      A * (good M J H δ A B).indicator (fun _ => (1:ℝ)) a := by
  classical
  have h1 : 0 ≤ (A^(q-1))⁻¹ * (M a)^q := by positivity
  have h2 : 0 ≤ A/B*J a := by positivity
  have h3 : 0 ≤ A * H.indicator (fun _ => (1:ℝ)) a :=
    mul_nonneg ha.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h4 : 0 ≤ A * (good M J H δ A B).indicator (fun _ => (1:ℝ)) a :=
    mul_nonneg ha.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases d : δ ≤ M a
  · by_cases h : M a ≤ A
    · by_cases j : J a ≤ B
      · by_cases k : a ∈ H
        · rw [indicator_of_mem k]
          linarith
        · rw [indicator_of_mem (show a ∈ good M J H δ A B from ⟨d,h,j,k⟩)]
          linarith
      · have he : A ≤ A/B*J a := by
          rw [div_mul_eq_mul_div,le_div_iff₀ hb]
          exact mul_le_mul_of_nonneg_left (not_le.mp j).le ha.le
        linarith
    · have he : M a ≤ (A^(q-1))⁻¹ * (M a)^q := by
        rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos ha _)]
        have hm' := hd.trans_le d
        calc
          _ ≤ (M a)^(q-1) * M a :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le (not_le.mp h).le
              (sub_nonneg.mpr hq.le)) hm
          _ = (M a)^q := by rw [Real.rpow_sub hm',Real.rpow_one,div_mul_cancel₀ _ hm'.ne']
      linarith
  · linarith

theorem cond_sum (s : ℝ≥0) {u v : Ω → ℝ} (hu : Integrable u P)
    (hv : Integrable v P) (a : ℝ) :
    P[u + a • v | F s] =ᵐ[P] (fun ω => P[u | F s] ω + a * P[v | F s] ω) := by
  filter_upwards [condExp_add hu (show Integrable (a • v) P from hv.const_mul a) (F s),
    condExp_smul (μ:=P) a v (F s)] with ω h h'
  rw [h,Pi.add_apply,h',Pi.smul_apply,smul_eq_mul]

set_option maxHeartbeats 1800000 in
theorem success_probability {s : ℝ≥0} {M J w : WhiteData → ℝ} {H : Set WhiteData}
    {δ A B q c K ε p : ℝ} (hd : 0 < δ) (ha : 0 < A) (hb : 0 < B) (hq : 1 < q)
    (hbudget : δ + (A^(q-1))⁻¹*K + A/B*K + A*ε + A*p ≤ c)
    (mM : Measurable M) (mJ : Measurable J) (mH : MeasurableSet H)
    (h0 : ∀ᵐ a ∂P.map (whiteRecord W), 0 ≤ M a ∧ 0 ≤ J a)
    (hM : Integrable (M ∘ whiteRecord W) P)
    (hQ : Integrable (fun ω => (M (whiteRecord W ω))^q) P)
    (hJ : Integrable (J ∘ whiteRecord W) P)
    (h : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      c ≤ P[M ∘ whiteRecord W | F s] ω ∧
      P[fun z => (M (whiteRecord W z))^q | F s] ω ≤ K ∧
      P[J ∘ whiteRecord W | F s] ω ≤ K ∧ P[ticket W H | F s] ω ≤ ε) :
    ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      p ≤ P[ticket W (good M J H δ A B) | F s] ω := by
  let a := (A^(q-1))⁻¹
  let b := A/B
  let S := good M J H δ A B
  let Q := fun z => (M (whiteRecord W z))^q
  let d := fun _ : Ω => δ
  let u := d + a • Q
  let v := u + b • (J ∘ whiteRecord W)
  let y := v + A • ticket W H
  have hH := ticket_int W mH
  have hS := ticket_int W (good_meas mM mJ mH δ A B)
  have id' : Integrable d P := integrable_const _
  have iu : Integrable u P := id'.add (hQ.const_mul a)
  have iv : Integrable v P := iu.add (hJ.const_mul b)
  have iy : Integrable y P := iv.add (hH.const_mul A)
  have he : M ∘ whiteRecord W ≤ᵐ[P] y + A • ticket W S := by
    filter_upwards [ae_of_ae_map (white_meas W).aemeasurable h0] with ω hω
    exact success_majorant (H:=H) hd ha hb hq (whiteRecord W ω) hω.1 hω.2
  have hl := condExp_mono (m:=F s) hM (iy.add (show Integrable (A • ticket W S) P from hS.const_mul A)) he
  filter_upwards [h,hl,cond_sum (F:=F) s id' hQ a,cond_sum (F:=F) s iu hJ b,
    cond_sum (F:=F) s iv hH A,cond_sum (F:=F) s iy hS A] with ω hω hm e1 e2 e3 e4 hw
  obtain ⟨hc,hq',hj,hh⟩ := hω hw
  have ed : P[d | F s] ω = δ := congrFun (condExp_const (μ:=P) (F.le s) δ) ω
  rw [e4,e3,e2,e1,ed] at hm
  have h1 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ a by unfold a; positivity)
  have h2 := mul_le_mul_of_nonneg_left hj (show 0 ≤ b by unfold b; positivity)
  have h3 := mul_le_mul_of_nonneg_left hh ha.le
  apply le_of_mul_le_mul_left _ ha
  change δ + a*K + b*K + A*ε + A*p ≤ c at hbudget
  linarith only [hc,hm,h1,h2,h3,hbudget]

end DotCM.Mix
#check @DotCM.Mix.good_meas
#print axioms DotCM.Mix.good_meas
#check @DotCM.Mix.success_constants
#print axioms DotCM.Mix.success_constants
#check @DotCM.Mix.success_majorant
#print axioms DotCM.Mix.success_majorant
#check @DotCM.Mix.cond_sum
#print axioms DotCM.Mix.cond_sum
#check @DotCM.Mix.success_probability
#print axioms DotCM.Mix.success_probability
