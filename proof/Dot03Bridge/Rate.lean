import Dot03Bridge.Step

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Tail Unified.Local18.Backward
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ} {q w a b C γ : ℝ}


def closedEvent (H : ℝ≥0 → Ω → ℝ) (b : ℝ) :=
  {ω | (⨅ s : Icc (0:ℝ≥0) 1, H s.val ω) ≤ b}

theorem before {ω : Ω} (hl : Tendsto (fun s => H s ω) (𝓝[<] 1) (𝓝 (H 1 ω)))
    (he : ω ∈ closedEvent H b) (hab : b < a) : ω ∈ crossed H a := by
  have : Nonempty (Icc (0:ℝ≥0) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  by_contra h
  have hh : ∀ s : ℝ≥0, s < 1 → a ≤ H s ω := by
    intro s hs
    exact le_of_not_gt fun hv => h (crossed_iff.mpr ⟨s,hs,hv⟩)
  have := nhdsLT_neBot_of_exists_lt ⟨(0:ℝ≥0),zero_lt_one⟩
  apply hab.not_ge
  refine le_trans ?_ (show (⨅ s : Icc (0:ℝ≥0) 1, H s.val ω) ≤ b from he)
  apply le_ciInf
  rintro ⟨s,_,hle⟩
  rcases hle.eq_or_lt with rfl | hs
  · exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono hh)
  exact hh s hs

theorem Regular.closed (h : Regular F P H q w) (b : ℝ) :
    MeasurableSet[F 1] (closedEvent H b) := by
  let u := denseSeq ℝ
  have hm : MeasurableSet[F 1] {ω | ∀ n, b < u n → ω ∈ crossed H (u n)} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro n
    by_cases hn : b < u n
    · simpa only [hn, true_implies, setOf_mem_eq] using
        (show MeasurableSet[F 1] {ω | ω ∈ crossed H (u n)} from h.event _)
    simp [hn]
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  apply eventuallyEqSet_iff.2
  filter_upwards [h.left] with ω hw
  refine ⟨fun he n hn => before hw he hn,?_⟩
  intro hall
  change (⨅ s : Icc (0:ℝ≥0) 1, H s.val ω) ≤ b
  by_contra! hn
  obtain ⟨_,⟨n,rfl⟩,hb,hu⟩ := (denseRange_denseSeq ℝ).exists_between hn
  obtain ⟨s,hs,hv⟩ := crossed_iff.mp (hall n hb)
  have bdd : BddBelow (range (fun s : Icc (0:ℝ≥0) 1 => H s.val ω)) :=
    ⟨0,by rintro _ ⟨t,rfl⟩; exact h.data.positive t.val t.property.2 ω⟩
  exact hu.not_ge ((ciInf_le bdd ⟨s,bot_le,hs.le⟩).trans hv.le)

def slope (β C : ℝ) := (1-β)/(8*(C+1))
def rate (β C : ℝ) := Real.log 2 * slope β C

variable {β : ℝ}

theorem rate_pos (hb : β ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C) : 0 < rate β C :=
  mul_pos (Real.log_pos (by norm_num)) (div_pos (sub_pos.mpr hb.2) (by positivity))

theorem geom (y : ℝ) (n : ℕ) (hn : y ≤ (n:ℝ)+1) :
    (1/2:ℝ)^n ≤ 2 * Real.exp (-(Real.log 2)*y) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  calc
    _ = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
      simp
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2)*y) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hn hl.le]
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem Regular.iterate (h : Regular F P H q w) (tail : AtEntrance P F H w γ C)
    (hg : γ ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C) (hw : 1 ≤ w) (n : ℕ)
    (hn : (n:ℝ) * (4*(C+1)*w^γ) < w - b) (hb : 0 ≤ b) :
    P.real (closedEvent H b) ≤ (1/2:ℝ)^n := by
  let d := 4*(C+1)*w^γ
  have hw' : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hd : 0 < d := by unfold d; positivity
  let L (i : ℕ) := w-i*d
  have high (i) : L i ≤ w := sub_le_self _ (by positivity)
  have low (i) (hi : i ≤ n) : b < L i :=
    lt_sub_comm.mp ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le).trans_lt hn)
  have prob (i : ℕ) (hi : i ≤ n) : P.real (crossed H (L i)) ≤ (1/2:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle := Nat.le_of_succ_le hi
      have gap : L i - L (i+1) = d := by unfold L; push_cast; ring
      have step := h.one_step tail (high i)
        (show L (i+1) ≤ L i from sub_nonneg.mp (gap.symm ▸ hd.le : 0 ≤ L i - L (i+1)))
      rw [gap] at step
      have costle : C*(1+(L i)^γ) ≤ d/2 := by
        have hpow := Real.rpow_le_rpow (hb.trans (low i hle).le) (high i) hg.1.le
        have h1 := Real.one_le_rpow hw hg.1.le
        unfold d
        nlinarith [mul_le_mul_of_nonneg_left hpow hc,mul_le_mul_of_nonneg_left h1 hc]
      apply le_of_mul_le_mul_right _ hd
      refine step.trans ((mul_le_mul_of_nonneg_left costle measureReal_nonneg).trans ?_)
      rw [pow_succ,mul_assoc,show (1/2:ℝ)*d=d/2 by ring]
      exact mul_le_mul_of_nonneg_right (ih hle) (by positivity)
  refine le_trans ?_ (prob n le_rfl)
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [h.left] with ω hw he
  exact before hw he (low n le_rfl)

theorem Regular.descent (h : Regular F P H q w) (tail : AtEntrance P F H w γ C)
    (hg : γ ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C) (hw : 0 ≤ w) (hb : β ∈ Ioo (0:ℝ) 1) :
    P.real (closedEvent H (β*w)) ≤ 2 * Real.exp (-rate β C * w^(1-γ)) := by
  have hr : 0 < slope β C := div_pos (sub_pos.mpr hb.2) (by positivity)
  have hr' : slope β C ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<8*(C+1))).mpr
    (by linarith [hb.1])
  let y := slope β C * w^(1-γ)
  rw [rate, ← neg_mul, mul_assoc]
  rcases le_total w 1 with hsmall | hw'
  · have hy : y ≤ 1 := by
      unfold y
      exact (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ w^(1-γ))).trans
        (by rw [one_mul]; exact Real.rpow_le_one hw hsmall (sub_nonneg.mpr hg.2.le))
    exact le_trans (by simp :
      P.real (closedEvent H (β*w)) ≤ (1/2:ℝ)^0) (geom y 0 (by simpa using hy))
  let n := ⌊y⌋₊
  refine le_trans (h.iterate tail hg hc hw' n ?_ (mul_nonneg hb.1.le hw))
    (geom y n (Nat.lt_floor_add_one y).le)
  have hp : 0 < w := lt_of_lt_of_le zero_lt_one hw'
  have hpow : w^(1-γ) * w^γ = w := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ y * (4*(C+1)*w^γ) := mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ y by unfold y; positivity)) (by positivity)
    _ = (1-β)*w/2 := by
      unfold y slope
      have hcp : 0 < C+1 := by positivity
      field_simp
      nlinarith [congrArg (fun z : ℝ => (1-β)*z) hpow]
    _ < _ := by nlinarith [mul_pos (sub_pos.mpr hb.2) hp]

end Dot03Bridge
#check Dot03Bridge.Regular.descent
#print axioms Dot03Bridge.Regular.closed
#print axioms Dot03Bridge.Regular.descent
