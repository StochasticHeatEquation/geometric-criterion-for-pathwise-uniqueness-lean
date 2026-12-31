import Unified.DotTakeover.BoxTail
import Unified.Local17.ScaledComparison

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxTail
open Unified.Local17 Unified.Local17.Physical

theorem Kbox_meas (L : ℝ) : MeasurableSet (Kbox L) :=
  (measurableSet_le measurable_const (moment_meas zero_lt_one)).inter
    (measurableSet_le (moment_meas (by norm_num : (0:ℝ)<128)) measurable_const)

theorem auxiliary_meas (l m : ℝ) : Measurable (auxiliary l m) :=
  ((moment_meas (by norm_num : (0:ℝ)<128)).pow_const l).mul
    ((measurable_const.add (moment_meas zero_lt_one)).pow_const (-m))

theorem wide_meas : Measurable wide := auxiliary_meas (1/4) 8
theorem W_meas : Measurable W :=
  (((wide_meas.add (auxiliary_meas (1/8) 8)).add (auxiliary_meas (3/4) 8)).add
    (auxiliary_meas (1/4) 6))

theorem auxiliary_upper {μ : FM} {A l m : ℝ} (hA : moment μ 128 ≤ A)
    (hl : 0 ≤ l) (hm : 0 ≤ m) : auxiliary l m μ ≤ A ^ l := by
  have y := y_nonneg μ
  have z : 1 ≤ 1+moment μ 1 := by linarith [z_nonneg μ]
  have b : (1+moment μ 1)^(-m) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one z (neg_nonpos.mpr hm)
  unfold auxiliary
  exact (mul_le_of_le_one_right (Real.rpow_nonneg y _) b).trans
    (Real.rpow_le_rpow y hA hl)

theorem wide_upper {μ : FM} {A : ℝ} (hA : moment μ 128 ≤ A) :
    wide μ ≤ A^(1/4:ℝ) := auxiliary_upper hA (by norm_num) (by norm_num)

/-- Exact upstream spectral witness clauses, stated on the actual physical
zoomed kernel full K k b. The 'Integrable' conjuncts just retain the
finiteness in the original real expectation assertions. -/
def EigenRead (K : Law) (k ρ : ℝ) (F : FM → ℝ) :=
  ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable F (full K k b μ) ∧
    act (full K k b) F μ = b^ρ * F μ

def MainRead (K : Law) (k ρ : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
    Integrable wide (full K k b μ) ∧ act (full K k b) wide μ ≤ C*b^ρ*wide μ

def WiderRead (K : Law) (k ρ : ℝ) :=
  ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      Integrable (auxiliary l m) (full K k b μ) ∧
        act (full K k b) (auxiliary l m) μ ≤ C*b^ρ*(wide μ+auxiliary l m μ)

theorem W_return_bound {K : Law} {k ρ : ℝ} (hm : MainRead K k ρ) (hw : WiderRead K k ρ)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ ∈ Kbox A,
      Integrable W (full K k b μ) ∧ act (full K k b) W μ ≤ C*b^ρ := by
  obtain ⟨C0,c0,h0⟩ := hm
  obtain ⟨C1,c1,h1⟩ := hw (1/8) (by constructor<;>norm_num) 8 (by constructor<;>norm_num)
  obtain ⟨C2,c2,h2⟩ := hw (3/4) (by constructor<;>norm_num) 8 (by constructor<;>norm_num)
  obtain ⟨C3,c3,h3⟩ := hw (1/4) (by constructor<;>norm_num) 6 (by constructor<;>norm_num)
  let C := 1 + (C0*A^(1/4:ℝ) + C1*(A^(1/4:ℝ)+A^(1/8:ℝ)) +
    C2*(A^(1/4:ℝ)+A^(3/4:ℝ)) + C3*(A^(1/4:ℝ)+A^(1/4:ℝ)))
  have cpos : 0 < C := by unfold C; positivity
  refine ⟨C,cpos,fun b hb μ hμ => ?_⟩
  obtain ⟨i0,h0'⟩ := h0 b hb μ
  obtain ⟨i1,h1'⟩ := h1 b hb μ
  obtain ⟨i2,h2'⟩ := h2 b hb μ
  obtain ⟨i3,h3'⟩ := h3 b hb μ
  have a0 := wide_upper hμ.2
  have a1 := auxiliary_upper (μ:=μ) (l:=1/8) (m:=8) hμ.2 (by norm_num) (by norm_num)
  have a2 := auxiliary_upper (μ:=μ) (l:=3/4) (m:=8) hμ.2 (by norm_num) (by norm_num)
  have a3 := auxiliary_upper (μ:=μ) (l:=1/4) (m:=6) hμ.2 (by norm_num) (by norm_num)
  have p : 0 ≤ b^ρ := Real.rpow_nonneg hb.1.le _
  refine ⟨((i0.add i1).add i2).add i3,?_⟩
  have l0 := h0'.trans (mul_le_mul_of_nonneg_left a0 (mul_nonneg c0 p))
  have l1 := h1'.trans (mul_le_mul_of_nonneg_left (add_le_add a0 a1) (mul_nonneg c1 p))
  have l2 := h2'.trans (mul_le_mul_of_nonneg_left (add_le_add a0 a2) (mul_nonneg c2 p))
  have l3 := h3'.trans (mul_le_mul_of_nonneg_left (add_le_add a0 a3) (mul_nonneg c3 p))
  have eq : act (full K k b) W μ = act (full K k b) wide μ +
    act (full K k b) (auxiliary (1/8) 8) μ +
    act (full K k b) (auxiliary (3/4) 8) μ +
    act (full K k b) (auxiliary (1/4) 6) μ := by
    unfold act W
    have e := integral_add ((i0.add i1).add i2) i3
    simp only [Pi.add_apply] at e
    rw [e]
    have e := integral_add (i0.add i1) i2
    simp only [Pi.add_apply] at e
    rw [e,integral_add i0 i1]
  rw [eq]
  exact (add_le_add (add_le_add (add_le_add l0 l1) l2) l3).trans (by
    unfold C
    nlinarith only [p])

theorem full_markov (K : Law) [∀ t, IsMarkovKernel (K t)] (k b : ℝ) (μ : FM) :
    IsProbabilityMeasure (full K k b μ) := by
  rw [full,Kernel.map_apply _ (focus_meas _ _ _)]
  exact (Measure.isProbabilityMeasure_map_iff (focus_meas _ _ _).aemeasurable).mpr inferInstance

/-- Same constants and Q_b as the original box-return statement.
The tail, eigenrelation, positive box infimum, and wider-weight bound
are precisely the spectral conclusions, not supplementary hypotheses. -/
theorem box_return {K : Law} [∀ t, IsMarkovKernel (K t)] {k ρ : ℝ}
    (F : FM → ℝ) (mf : Measurable F) (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (h0 : F 0 = 0) (hext : SpectralExtension F)
    (pos : positiveBoxes F) (eig : EigenRead K k ρ F)
    (main : MainRead K k ρ) (wider : WiderRead K k ρ)
    {A : ℝ} (hA : 0 < A) (hne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ ∈ Kbox A,
        cA * b^ρ ≤ readQ K focus k b ((Kbox L).indicator fun _ => (1:ℝ)) μ := by
  obtain ⟨a,ha,low⟩ := pos A hA
  obtain ⟨C,hC,bound⟩ := W_return_bound main wider hA
  obtain ⟨e,he,hm,htail,hdec⟩ := box_eigenfunction_tail F hF h0 hext
  obtain ⟨L,hL,hle⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (htail.eventually (gt_mem_nhds (show 0 < a/(2*C) by positivity)))).exists
  have hLp := zero_lt_one.trans_le hL
  let B := L^(1/4:ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos hLp _
  refine ⟨L,a/(2*B),hLp,by positivity,fun b hb μ hμ => ?_⟩
  let Q := full K k b μ
  letI : IsProbabilityMeasure Q := full_markov K k b μ
  obtain ⟨iF,hEq⟩ := eig b hb μ
  obtain ⟨iW,hW⟩ := bound b hb μ hμ
  have hFμ : a ≤ F μ := low μ hμ
  have htail : (∫ y in (Kbox L)ᶜ, F y ∂Q) ≤ e L * ∫ y, W y ∂Q := by
    rw [← integral_indicator (Kbox_meas L).compl,← integral_const_mul]
    exact integral_mono (iF.indicator (Kbox_meas L).compl) (iW.const_mul _) (hdec L)
  have hMain : (∫ y in (Kbox L)ᶜ, F y ∂Q) ≤ (a/2)*b^ρ := by
    refine htail.trans ?_
    have hq : 0 ≤ b^ρ := Real.rpow_nonneg hb.1.le _
    have eC : e L * C ≤ a/2 := by
      have h := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hle
      linarith
    exact (mul_le_mul_of_nonneg_left hW (he L)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right eC hq)
  have hIn : (∫ y in Kbox L, F y ∂Q) ≤ B * Q.real (Kbox L) := by
    calc
      _ ≤ ∫ y in Kbox L, B ∂Q :=
        integral_mono_ae iF.integrableOn (integrable_const B)
          ((ae_restrict_mem (Kbox_meas L)).mono fun y hy => (hF y).2.trans (wide_upper hy.2))
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  have hSplit := integral_add_compl (Kbox_meas L) iF
  have hlo : (a/2)*b^ρ ≤ B * Q.real (Kbox L) := by
    have hh := mul_le_mul_of_nonneg_left hFμ (Real.rpow_nonneg hb.1.le ρ)
    change (∫ y, F y ∂Q) = b^ρ*F μ at hEq
    rw [← hEq] at hh
    linarith only [hIn,hMain,hSplit,hh]
  have me : Measurable ((Kbox L).indicator fun _ => (1:ℝ)) :=
    measurable_const.indicator (Kbox_meas L)
  rw [← full_read me b μ]
  change (a/(2*B))*b^ρ ≤ ∫ y, (Kbox L).indicator (fun _ => (1:ℝ)) y ∂Q
  rw [integral_indicator (Kbox_meas L),setIntegral_const,smul_eq_mul,mul_one]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*B)]
  linarith only [hlo]

theorem box_return_inf {K : Law} [∀ t, IsMarkovKernel (K t)] {k ρ : ℝ}
    (F : FM → ℝ) (mf : Measurable F) (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (h0 : F 0 = 0) (hext : SpectralExtension F)
    (pos : positiveBoxes F) (eig : EigenRead K k ρ F)
    (main : MainRead K k ρ) (wider : WiderRead K k ρ)
    {A : ℝ} (hA : 0 < A) (hne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      cA*b^ρ ≤ sInf ((fun μ => readQ K focus k b ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  obtain ⟨L,c,hL,hc,low⟩ := box_return F mf hF h0 hext pos eig main wider hA hne
  refine ⟨L,c,hL,hc,fun b hb => le_csInf (hne.image _) ?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact low b hb μ hμ

#print axioms box_return_inf
#print axioms W_return_bound
#print axioms box_return
end Unified.DotTakeover.BoxTail
