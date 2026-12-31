import Unified.DotTakeover.SampleUpperArithmetic
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (bigL tau L_pos tau_pos)

theorem normalized_scale_bound {u a b σ L0 : ℝ} (hu : 0<u) (ha : 1≤a)
    {J : ℕ} (hJ : 0<J) (hL0 : 0≤L0)
    (hlow : tau u*(u^b)^(1-1/a)/2 ≤ (J:ℝ)*u^b)
    (hlog : 1+Real.log J ≤ L0*bigL u) :
    (1+Real.log J)*(u^b*(tau u)^(-a)*u^σ+Real.sqrt u*tau u)/((J:ℝ)*u^b) ≤
      (2*L0)*(bigL u)^(2*a+3)*(u^(b/a-a-1+σ)+u^(1/2-b*(1-1/a))) := by
  let η := u^b
  let D := tau u*η^(1-1/a)
  let A := η*(tau u)^(-a)*u^σ
  let B := Real.sqrt u*tau u
  have hη : 0<η := Real.rpow_pos_of_pos hu _
  have hD : 0<D := mul_pos (tau_pos hu) (Real.rpow_pos_of_pos hη _)
  have hA : 0≤A := mul_nonneg (mul_nonneg hη.le (Real.rpow_nonneg (tau_pos hu).le _)) (Real.rpow_nonneg hu.le _)
  have hB : 0≤B := mul_nonneg (Real.sqrt_nonneg _) (tau_pos hu).le
  have hJ' : 0<(J:ℝ)*η := mul_pos (by exact_mod_cast hJ) hη
  have hlow' : D/2≤(J:ℝ)*η := hlow
  have hlog' : 0≤1+Real.log (J:ℝ) := by
    have h := Real.log_nonneg (show 1≤(J:ℝ) by exact_mod_cast hJ)
    linarith
  have h1 : (1+Real.log J)*(A+B)/((J:ℝ)*η) ≤ (L0*bigL u)*(A+B)/(D/2) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (add_nonneg hA hB)) hJ'.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hL0 (L_pos u).le) (add_nonneg hA hB)) (by positivity) hlow')
  change (1+Real.log J)*(A+B)/((J:ℝ)*η) ≤ _
  apply h1.trans
  have heq : (L0*bigL u)*(A+B)/(D/2) =
      2*L0*bigL u*(A/D+B/D) := by field_simp <;> ring
  rw [heq,show A/D=(bigL u)^(2*a+2)*u^(b/a-a-1+σ) from scale_small_identity hu,
    show B/D=u^(1/2-b*(1-1/a)) from scale_large_identity hu]
  have hL : 1≤bigL u := by simp [bigL,abs_nonneg]
  have hLp : 0<bigL u := L_pos u
  have hpow : bigL u ≤ (bigL u)^(2*a+3) := calc
    _ = (bigL u)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have hp1 : 0≤u^(b/a-a-1+σ) := Real.rpow_nonneg hu.le _
  have hp2 : 0≤u^(1/2-b*(1-1/a)) := Real.rpow_nonneg hu.le _
  have he1 : bigL u*(bigL u)^(2*a+2) = (bigL u)^(2*a+3) := calc
    _ = (bigL u)^(1:ℝ)*(bigL u)^(2*a+2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hLp]; congr 1; ring
  calc
    _ = 2*L0*((bigL u)^(2*a+3)*u^(b/a-a-1+σ)+bigL u*u^(1/2-b*(1-1/a))) := by rw [← he1]; ring
    _ ≤ 2*L0*((bigL u)^(2*a+3)*u^(b/a-a-1+σ)+(bigL u)^(2*a+3)*u^(1/2-b*(1-1/a))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow hp2)) (by positivity)
    _ = _ := by ring

theorem normalized_error_bound {a b L0 : ℝ} (ha : 1≤a) (hL0 : 0≤L0) :
    ∃ C ≥ 0, ∀ {u : ℝ}, 0<u → u≤1/2 → ∀ {J : ℕ}, 0<J →
    tau u*(u^b)^(1-1/a)/2 ≤ (J:ℝ)*u^b →
    1+Real.log J ≤ L0*bigL u →
    (1+Real.log J)*u^(3+b*(1-1/a))/((J:ℝ)*u^b) ≤ C*u := by
  obtain ⟨K,hK,hb⟩ := log_dominated (p:=2) (β:=3) (by norm_num) (by norm_num)
  refine ⟨2*L0*K,by positivity,?_⟩
  intro u hu hu' J hJ hlow hlog
  let D := tau u*(u^b)^(1-1/a)
  let M := 3+b*(1-1/a)
  have hD : 0<D := mul_pos (tau_pos hu) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu _) _)
  have hJ' : 0<(J:ℝ)*u^b := mul_pos (by exact_mod_cast hJ) (Real.rpow_pos_of_pos hu _)
  have h1 : (1+Real.log J)*u^M/((J:ℝ)*u^b) ≤ L0*bigL u*u^M/(D/2) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hu.le _)) hJ'.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hL0 (L_pos u).le) (Real.rpow_nonneg hu.le _)) (by positivity) hlow)
  change (1+Real.log J)*u^M/((J:ℝ)*u^b) ≤ _
  apply h1.trans
  rw [show L0*bigL u*u^M/(D/2) = 2*L0*bigL u*(u^M/D) by field_simp <;> ring,
    show u^M/D = (bigL u)^2*u^(M-1-b*(1-1/a)) from scale_error_identity hu,
    show M-1-b*(1-1/a)=2 by dsimp [M]; ring]
  have h2 : u^(2:ℝ)*(bigL u)^(3:ℝ) ≤ K*u := by simpa [Real.rpow_one] using hb u hu hu'
  have h3 : (bigL u)^(3:ℝ)=(bigL u)^3 := by exact Real.rpow_natCast _ 3
  rw [h3] at h2
  have h := mul_le_mul_of_nonneg_left h2 (show 0≤2*L0 by positivity)
  nlinarith only [h]

theorem final_rate_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0<u i) {a b σ A E : ℝ}
    (ha : 1≤a) (hp1 : 0<b/a-a-1+σ) (hp2 : 0<1/2-b*(1-1/a)) :
    Tendsto (fun i => A*(bigL (u i))^(2*a+3)*((u i)^(b/a-a-1+σ)+(u i)^(1/2-b*(1-1/a)))+E*u i)
      atTop (𝓝 0) := by
  have hpβ : 0<2*a+3 := by linarith
  have h1 := log_power_tendsto hu hp hp1 hpβ
  have h2 := log_power_tendsto hu hp hp2 hpβ
  have h := ((tendsto_const_nhds (x:=A)).mul (h1.add h2)).add ((tendsto_const_nhds (x:=E)).mul hu)
  have he : (fun i => A*(bigL (u i))^(2*a+3)*((u i)^(b/a-a-1+σ)+(u i)^(1/2-b*(1-1/a)))+E*u i) =
      fun i => A*((u i)^(b/a-a-1+σ)*(bigL (u i))^(2*a+3)+(u i)^(1/2-b*(1-1/a))*(bigL (u i))^(2*a+3))+E*u i := by ext i; ring
  rw [he]
  simpa only [zero_add,mul_zero,add_zero] using h

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.normalized_scale_bound
#print axioms Unified.DotTakeover.SampleUpper.normalized_error_bound
#print axioms Unified.DotTakeover.SampleUpper.final_rate_tendsto

