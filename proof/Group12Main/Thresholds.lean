import Group12Main.Core64
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group12.Drift
variable {x S C z : ℝ}
theorem short_constant {T : ℝ} (h : 1 ≤ S) (u : S ≤ T) (hc : 0 ≤ C)
    (hd : 0 ≤ x) (hz : 0 ≤ z) :
    coeff S * (1+S*x) + ((1+S*x)+C)/(1+z) ≤
      (4:ℝ)^12 * (1+T*x) + ((1+T*x)+C) := by
  have sp := zero_lt_one.trans_le h
  have g : coeff S ≤ (4:ℝ)^12 := by
    unfold coeff
    split
    next a => exact (pow_le_one₀ (by positivity) a).trans (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) h) 12
  have r := add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_right u hd)
  exact add_le_add (mul_le_mul g r (by positivity) (by positivity))
    ((div_le_self (by positivity) (le_add_of_nonneg_right hz)).trans (add_le_add r le_rfl))

theorem choose_scale {D : ℝ} (hd : 128 ≤ D) :
    ∃ d : ℝ, d ∈ Ioo (0:ℝ) 1 ∧ d ≤ 1/1024 ∧
      8192 * Real.sqrt D * d < 1 ∧
      1+(D-1)*d ∈ Icc (1:ℝ) 64 ∧ 1+(2*D-1)*d ∈ Icc (1:ℝ) D := by
  have dp : 0 < D := by linarith
  let d := min (min (1/1024:ℝ) (1/(2*D))) (1/(16384*Real.sqrt D))
  have pd : 0 < d := by unfold d; positivity
  have ud : d ≤ 1/1024 := (min_le_left _ _).trans (min_le_left _ _)
  have upper : d * (2*D) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2*D)).mp
    ((min_le_left _ _).trans (min_le_right _ _) : d ≤ 1/(2*D))
  have q : d * (16384*Real.sqrt D) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (min_le_right _ _ : d ≤ 1/(16384*Real.sqrt D))
  have big := mul_nonneg (show 0 ≤ D-1 by linarith) pd.le
  refine ⟨d,⟨pd,by linarith⟩,ud,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem choose_R {q c B : ℝ} (h : c * (1+B) < q) (C : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℝ, R < z →
      c*(1+B) + ((1+B)+C)/(1+z) ≤ q := by
  let e := q-c*(1+B)
  have pe : 0 < e := sub_pos.mpr h
  let R := max 1 (((1+B)+C)/e)
  have pr : 1 ≤ R := le_max_left _ _
  refine ⟨R,pr,fun z hz => ?_⟩
  have b : ((1+B)+C)/e ≤ 1+z :=
    (le_max_right _ _).trans (by change R ≤ _; linarith)
  have d : ((1+B)+C)/(1+z) ≤ e :=
    (div_le_iff₀ (by linarith)).mpr (by rw [mul_comm]; exact (div_le_iff₀ pe).mp b)
  unfold e at d
  linarith

theorem choose_a {q B R : ℝ} (hq : 0 < q) (hb : 0 ≤ B) (hr : 1 ≤ R) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * (2+2*B) * (1+R)^12 ≤ q := by
  have rp : 0 < R := by linarith
  let x := (2+2*B)*(1+R)^12
  have xp : 0 < x := by unfold x; positivity
  refine ⟨min 1 (q/x),by positivity,min_le_left _ _,?_⟩
  rw [mul_assoc]
  exact (le_div_iff₀ xp).mp (min_le_right _ _)

lemma budget {a T c y Y Z π : ℝ}
    (ha : 0 < a) (hp : 0 < S) (ht : 0 < T) (hc : 0 < c)
    (mr : Y ≤ T*y) (lo : Z ≤ ((a^9/(2*S*T))/c)*Y)
    (mix : π ≤ (a^9/(2*S*T))*Y + c*Z) :
    S*π ≤ a^9*y := by
  have m := mul_le_mul_of_nonneg_left lo hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at m
  apply (mul_le_mul_of_nonneg_left (mix.trans (add_le_add le_rfl m)) hp.le).trans
  have hh := mul_le_mul_of_nonneg_left mr (show 0 ≤ a^9/(2*S*T) by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add hh hh) hp.le).trans_eq (by field_simp; ring)

end SHEUnified.Group12.Drift
end

#check SHEUnified.Group12.Drift.short_constant
#print axioms SHEUnified.Group12.Drift.short_constant
#check SHEUnified.Group12.Drift.choose_scale
#print axioms SHEUnified.Group12.Drift.choose_scale
#check SHEUnified.Group12.Drift.choose_R
#print axioms SHEUnified.Group12.Drift.choose_R
#check SHEUnified.Group12.Drift.choose_a
#print axioms SHEUnified.Group12.Drift.choose_a
#check SHEUnified.Group12.Drift.budget
#print axioms SHEUnified.Group12.Drift.budget
