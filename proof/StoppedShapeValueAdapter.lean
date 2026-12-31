import Stop12
import Unified.DotTakeover.StoppedShapeUnified
open MeasureTheory Set Real Polynomial
open scoped NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.DotTakeover.ShapeTransform
open Unified.DotTakeover.ShapeGenerator
open Unified.Theory08

variable (P : Gen.Par)
theorem exact_xmem : P.x₀ ∈ Icc (1/3:ℝ) (1/√6) := by
  have hs : √(6:ℝ) = 2*√(3/2:ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
    have g := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
    nlinarith [Real.sqrt_nonneg (6:ℝ),Real.sqrt_nonneg (3/2:ℝ)]
  have hp : 0 < 2*P.k+1 := by
    have hpos := Real.sqrt_pos.mpr (show (0:ℝ) < 3/2 by norm_num)
    linarith [P.k0]
  refine ⟨P.xmem.1,?_⟩
  unfold x₀
  rw [inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [P.k0]

theorem exact_beta : P.β ∈ Icc (0:ℝ) ((1-2*P.x₀)/(1-P.x₀)) := by
  have hx : P.x₀ < 1 := by linarith [P.xmem.2]
  refine ⟨P.beta.1,(le_div_iff₀ (sub_pos.mpr hx)).2 ?_⟩
  have ep : P.p ≤ 1 := by unfold p; linarith [P.a2]
  nlinarith [P.deq,P.peq]

theorem exact_scale : certificateScale P.x₀ P.β = P.Lambda := by
  unfold certificateScale Lambda c φ
  dsimp only
  rw [P.deq,P.peq,inv_eq_one_div]

theorem D_eval_eq (q : Polynomial ℝ) (v : ℝ) :
    (Unified.DotTakeover.ShapeTransform.D q).eval v = CertSign.D (fun x => q.eval x) v := by
  unfold Unified.DotTakeover.ShapeTransform.D CertSign.D
  simp only [eval_sub,eval_mul,eval_X,eval_one,eval_C]
  rw [(q.hasDerivAt v).deriv]

theorem positive_sharp_eq (q : Polynomial ℝ) {z : ℝ} (hz : 0 < z) :
    P.sharp (fun v => q.eval v) z = Bsharp P.x₀ P.β q z := by
  obtain ⟨hx,hβ⟩ := admissible_kernel_rectangle P.exact_xmem P.exact_beta
  unfold Bsharp
  rw [sharp_eq_original (P.exact_scale ▸ P.lp : 0 < certificateScale P.x₀ P.β) hz,
    P.exact_scale,P.deq]
  unfold Gen.Par.sharp Ω RB v
  congr 1
  unfold CertSign.R Unified.DotTakeover.ShapeTransform.R
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  rw [kernel_original hx hβ hs,P.deq,P.peq,neg_sub]
  unfold CertSign.shift CertSign.arg CertSign.den shifted shiftDenom
  rw [D_eval_eq]
  rfl

theorem primitive_eq (q : Polynomial ℝ) {z : ℝ} (hz : 0 ≤ z) :
    P.H (fun v => q.eval v) z = ∫ r in (0:ℝ)..z, Bsharp P.x₀ P.β q r := by
  unfold H
  rw [intervalIntegral.integral_of_le hz,intervalIntegral.integral_of_le hz]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  exact P.positive_sharp_eq q hr.1

theorem state_mass_eq (ρ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (P.stateAt (ρ : Measure ℝ) h x hh).z = Unified.NGL.Z h P.k x ρ := by
  change (∫ y, P.weight h x y ∂(ρ : Measure ℝ)) = _
  rw [Gen.Par.Physical.weight_eq P hh x]
  rfl

theorem state_law_eq (ρ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ)
    (hz : 0 < (P.stateAt (ρ : Measure ℝ) h x hh).z) :
    (P.stateAt (ρ : Measure ℝ) h x hh).n =
    normLaw (Unified.NGL.law P.c h P.k x ρ) := by
  change P.safeLaw (ρ : Measure ℝ) h x = _
  have hz' : 0 < ∫ y, P.weight h x y ∂(ρ : Measure ℝ) := hz
  unfold safeLaw
  rw [if_pos hz',normalized,normLaw,Unified.NGL.law,
    weightedLaw_mass P.c h P.k x hh, Gen.Par.Physical.weight_eq P hh x,one_div]
  rfl

theorem test_value (ρ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ)
    (q : Polynomial ℝ) (i : Fin 4) :
    let st := P.stateAt (ρ : Measure ℝ) h x hh
    Unified.NGL.value (Bsharp P.x₀ P.β q) i P.c h P.k x ρ =
      (![st.z * P.sharp (fun v => q.eval v) st.z,
        st.z * P.sharp (fun v => q.eval v) st.z * G st.n,
        st.z * P.sharp (fun v => q.eval v) st.z * C st.n,
        P.H (fun v => q.eval v) st.z] : Fin 4 → ℝ) i := by
  dsimp only
  let st := P.stateAt (ρ : Measure ℝ) h x hh
  have hz : mass (Unified.NGL.law P.c h P.k x ρ) = st.z :=
    (Unified.NGL.law_mass hh P.c P.k x ρ).trans (P.state_mass_eq ρ hh x).symm
  change _ = (![st.z * _, st.z * _ * _, st.z * _ * _, _] : Fin 4 → ℝ) i
  by_cases hzero : st.z = 0
  · rw [Unified.NGL.value_zero hh P.c _ i ((P.state_mass_eq ρ hh x).symm.trans hzero)]
    fin_cases i <;> simp [hzero,H,show (P.stateAt (ρ : Measure ℝ) h x hh).z = 0 from hzero]
  · have hp : 0 < st.z := lt_of_le_of_ne st.nz (Ne.symm hzero)
    unfold Unified.NGL.value shapeTests
    rw [hz,if_neg hzero,← P.state_law_eq ρ hh x hp,← P.positive_sharp_eq q hp,← P.primitive_eq q st.nz]
    fin_cases i <;> rfl

theorem certificate_values (ρ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ)
    (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0) :
    let st := P.stateAt (ρ : Measure ℝ) h x hh
    let A := suiteOf s j w b₀ f hj
    let V := fun (q : Polynomial ℝ) (r : Fin 4) =>
      Unified.NGL.value (Bsharp P.x₀ P.β q) r P.c h P.k x ρ
    P.psi A st.z st.n = V s 0 + V j 2 + V w 1 ∧
    P.test A st.z st.n = V s 0 + V j 2 + V w 1 - V b₀ 3 ∧
    P.H A.F st.z = V f 3 := by
  dsimp only
  have hs := P.test_value ρ hh x s 0
  have hj' := P.test_value ρ hh x j 2
  have hw := P.test_value ρ hh x w 1
  have hb := P.test_value ρ hh x b₀ 3
  have hf := P.test_value ρ hh x f 3
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue] at hs hj' hw hb hf
  refine ⟨?_,?_,?_⟩
  · rw [hs,hj',hw]
    rfl
  · rw [hs,hj',hw,hb]
    rfl
  · rw [hf]
    rfl

#print axioms certificate_values

#print axioms exact_xmem
#print axioms exact_beta
#print axioms exact_scale
#print axioms D_eval_eq
#print axioms positive_sharp_eq
#print axioms primitive_eq
#print axioms state_mass_eq
#print axioms state_law_eq
#print axioms test_value
end Gen.Par

