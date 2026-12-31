import Unified.WeakCutR3.PairShape
import Unified.WeakCutR3.PairNoise
import Unified.Local16.Sublinear
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Absorption under a restricted measure, with a random source.
The measurable envelope removes all measurability requirements on
the stopped supremum. No first moment of the clock is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Conv Unified.Local17.Short Unified.Stable
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.Pair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {G : Set Ω}

variable {Y : Ω → ℝ≥0 → ℝ≥0∞} {d : Ω → ℝ × ℝ → ℝ≥0∞}
    {S : Ω → ℝ≥0∞} {K : ℝ≥0∞} {t : ℝ≥0}

open Unified.Local16.Single (allowance allowance_finite sublinear)

theorem absorb_on {D A : ℝ≥0∞} (hc : D ≠ ∞) (hγ : 0 ≤ γ) (hg : γ < 1)
    {f : Ω → ℝ≥0∞} (hf : (∫⁻ ω, f ω ∂P) ≠ ∞)
    (h : (∫⁻ ω, f ω ∂P) ≤ A + D * (∫⁻ ω, f ω ^ γ ∂P)) :
    (∫⁻ ω, f ω ∂P) ≤ 2 * A + allowance (2*D) γ * P univ := by
  have hne : 2 * D ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hc
  have he : (2*D) * (∫⁻ ω, f ω ^ γ ∂P) ≤ allowance (2*D) γ * P univ + ∫⁻ ω, f ω ∂P := by
    rw [← lintegral_const_mul' _ _ hne]
    refine (lintegral_mono fun ω => sublinear (2*D) (f ω) hγ hg).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const]
  apply ENNReal.le_of_add_le_add_left hf
  rw [← two_mul]
  refine (mul_le_mul_right h 2).trans ?_
  rw [mul_add,← mul_assoc,add_comm (∫⁻ ω, f ω ∂P),add_assoc]
  exact add_le_add_right he _

def price (T : ℝ≥0) (a γ q : ℝ) (K : ℝ≥0∞) :=
  2 * ((2:ℝ≥0∞)^q * (front T)^q) +
    allowance (2 * ((2:ℝ≥0∞)^q * (noiseCost T a q K * factor T a γ q))) γ

theorem price_ne (T : ℝ≥0) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : 0 < q) (hK : K ≠ ∞) : price T a γ q K ≠ ∞ := by
  have hp := zero_lt_one.trans ha
  have hγ := (one_div_pos.mpr hp).le.trans hg
  have hn := noiseCost_ne T hp hq hK
  have hd := factor_ne T ha ha' hg' hq
  have hc := front_ne T
  exact ENNReal.add_ne_top.mpr ⟨by finiteness,allowance_finite (by finiteness) hγ hg'⟩

theorem local_bound {R N B : Ω → ℝ≥0∞} (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ)
    (hg' : γ < 1) (hq : 0 < q) (hK : K ≠ ∞) (hm : Measurable S)
    (hs : (∫⁻ ω, S ω ^ q ∂P) ≠ ∞)
    (hR : ∀ ω, R ω = front T * S ω + N ω)
    (hb : (∫⁻ ω, B ω ∂P) ≠ ∞)
    (hn : (∫⁻ ω, N ω ^ q ∂P) ≤ noiseCost T a q K * ∫⁻ ω, B ω ∂P)
    (he : ∀ᵐ ω ∂P, B ω ≤ factor T a γ q * (R ω ^ q)^γ) :
    (∫⁻ ω, R ω ^ q ∂P) ≤ price T a γ q K * (P univ + ∫⁻ ω, S ω ^ q ∂P) := by
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ha)).le.trans hg
  have hL := noiseCost_ne T (zero_lt_one.trans ha) hq hK
  have hD := factor_ne T ha ha' hg' hq
  have hC := ENNReal.rpow_ne_top_of_nonneg hq.le (front_ne T)
  have h2 : (2:ℝ≥0∞)^q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  have hu : (∫⁻ ω, R ω ^ q ∂P) ≤
      (2:ℝ≥0∞)^q * (front T ^ q * (∫⁻ ω, S ω ^ q ∂P) +
        noiseCost T a q K * ∫⁻ ω, B ω ∂P) := by
    refine le_trans (b:=∫⁻ ω, (2:ℝ≥0∞)^q * (front T^q * S ω^q + N ω^q) ∂P)
      (lintegral_mono ?_) ?_
    · intro ω
      change R ω ^ q ≤ (2:ℝ≥0∞)^q * (front T ^ q * S ω ^ q + N ω ^ q)
      rw [hR ω,← ENNReal.mul_rpow_of_nonneg (front T) (S ω) hq.le]
      exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq.le
    have hmS : Measurable (fun ω => front T ^ q * S ω ^ q) :=
      measurable_const.mul (hm.pow_const q)
    have hadd : (∫⁻ ω, front T ^ q * S ω ^ q + N ω ^ q ∂P) =
        (∫⁻ ω, front T ^ q * S ω ^ q ∂P) + ∫⁻ ω, N ω ^ q ∂P :=
      lintegral_add_left (μ:=P) hmS (fun ω => N ω ^ q)
    rw [lintegral_const_mul' _ _ h2, hadd, lintegral_const_mul' _ _ hC]
    exact mul_le_mul_right (add_le_add le_rfl hn) _
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hC hs, ENNReal.mul_ne_top hL hb⟩)) hu
  have hd := lintegral_mono_ae he
  rw [lintegral_const_mul' _ _ hD] at hd
  have h := absorb_on (A:=(2:ℝ≥0∞)^q * (front T^q * ∫⁻ ω, S ω^q ∂P))
    (ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top hL hD)) hγ hg' hf (by
      apply hu.trans
      rw [mul_add,mul_assoc ((2:ℝ≥0∞)^q) (noiseCost T a q K * factor T a γ q),
        mul_assoc (noiseCost T a q K)]
      exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hd _) _))
  apply h.trans
  rw [price,add_mul]
  apply add_le_add
  · rw [mul_assoc 2,mul_assoc ((2:ℝ≥0∞)^q)]
    exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right le_add_self _) _) _
  exact mul_le_mul_right le_self_add _

variable [IsProbabilityMeasure P]

theorem event (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1) (hq : 0 < q)
    (hK : K ≠ ∞) (hr : r ≤ T) (hm : Measurable S) (hs : (∫⁻ ω, S ω^q ∂P) ≠ ∞)
    (hf : ∀ᵐ ω ∂P, Tail.clock a r T H ω ≠ ∞)
    (hd : ∀ᵐ ω ∂P, Shape γ r T H Y d ω)
    (h : Maximal P F a q r T H J M K) (hG : MeasurableSet[F r] G)
    (hw : ∀ᵐ ω ∂P.restrict G, Flow r T J M Y d S ω) :
    (∫⁻ ω in G, total Y d r T ω ^ q ∂P) ≤
      price T a γ q K * (P G + ∫⁻ ω in G, S ω^q ∂P) := by
  choose U V tr meas est using h
  let N := fun n ω => Tail.maximum r T (U n) ω + Tail.maximum r T (V n) ω
  let R := fun n ω => front T * S ω + N n ω
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ha)).le.trans hg
  have hqa := div_pos hq (zero_lt_one.trans ha)
  have ht (n : ℕ) : ∀ᵐ ω ∂P.restrict G, total Y d r (cap a r T H n ω) ω ≤ R n ω := by
    filter_upwards [hw,ae_restrict_of_ae (tr n)] with ω hω h'
    exact total_le hr (cap_le ..) hω h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  have bound (n : ℕ) : (∫⁻ ω in G, R n ω ^ q ∂P) ≤
      price T a γ q K * (P G + ∫⁻ ω in G, S ω^q ∂P) := by
    have hb : (∫⁻ ω in G, budget a r T H n ω ^ (q/a) ∂P) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (lintegral_mono fun ω =>
        ENNReal.rpow_le_rpow (budget_le (zero_lt_one.trans ha) r T H n ω) hqa.le)
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hqa.le
        (ENNReal.natCast_ne_top _)) (measure_ne_top _ _)
    have hs' : (∫⁻ ω in G, S ω ^ q ∂P) ≠ ∞ := ne_top_of_le_ne_top hs
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    have e := local_bound (R:=R n) (N:=N n) ha ha' hg hg' hq hK hm hs' (fun _ => rfl)
      hb (est n G hG) (by
        filter_upwards [ae_restrict_of_ae hd,ht n] with ω hω hv
        rw [budget_eq (zero_lt_one.trans ha)]
        exact (clock_interp ha ha' hg hg' hq (cap_le ..) hω).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow hv hq.le) hγ) _))
    simpa only [Measure.restrict_apply_univ] using e
  have mr (n : ℕ) : Measurable (fun ω => R n ω ^ q) :=
    ((measurable_const.mul hm).add (meas n)).pow_const _
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u:=atTop) mr).trans
    (Filter.liminf_le_of_frequently_le' (f:=atTop)
      (u:=fun n : ℕ => ∫⁻ ω in G, R n ω ^ q ∂P)
      (Eventually.of_forall bound).frequently))
  filter_upwards [ae_restrict_of_ae hf,ae_all_iff.mpr ht] with ω hω hl
  refine le_liminf_of_le (h:=?_)
  filter_upwards [exhaust_time (zero_lt_one.trans ha) hω] with n hn
  exact ENNReal.rpow_le_rpow (show total Y d r T ω ≤ R n ω by simpa only [hn] using hl n) hq.le

theorem source (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1) (hq : 1 ≤ q)
    (hK : K ≠ ∞) (hr : r ≤ T) (hm : Measurable S) (hs : (∫⁻ ω, S ω^q ∂P) ≠ ∞)
    (hf : ∀ᵐ ω ∂P, Tail.clock a r T H ω ≠ ∞)
    (hd : ∀ᵐ ω ∂P, Shape γ r T H Y d ω)
    (h : Maximal P F a q r T H J M K) (hw : ∀ᵐ ω ∂P, Flow r T J M Y d S ω) :
    let R := fun ω => total Y d r T ω ^ q
    let A := fun ω => S ω ^ q
    let B := fun ω => Tail.clock a r T H ω ^ (1/a)
    let L := price T a γ q K
    L ≠ ∞ ∧ (∫⁻ ω, R ω ∂P) ≤ L * (1 + ∫⁻ ω, A ω ∂P) ∧
    (∫⁻ ω, B ω ∂P) ≠ ∞ ∧
    (∀ᵐ ω ∂P, condLExp (F r) P R ω ≤ L * (1 + condLExp (F r) P A ω)) ∧
    (∀ᵐ ω ∂P, condLExp (F r) P B ω < ∞) := by
  intro R A B L
  have hp := zero_lt_one.trans ha
  have hq0 := zero_lt_one.trans_le hq
  have hγ := (one_div_pos.mpr hp).le.trans hg
  have hL : L ≠ ∞ := price_ne T ha ha' hg hg' hq0 hK
  have he (G : Set Ω) (hG : MeasurableSet[F r] G) :=
    event ha ha' hg hg' hq0 hK hr hm hs hf hd h hG (ae_restrict_of_ae hw)
  have hi : (∫⁻ ω, R ω ∂P) ≤ L * (1 + ∫⁻ ω, A ω ∂P) := by
    simpa only [measure_univ,Measure.restrict_univ] using he univ MeasurableSet.univ
  have hR := ne_top_of_le_ne_top (ENNReal.mul_ne_top hL
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hs⟩)) hi
  have hb : (∫⁻ ω, B ω ∂P) ≠ ∞ := by
    have hD := factor_ne T ha ha' hg' hq0
    have e : ∀ᵐ ω ∂P, B ω ≤ 1 + (allowance (factor T a γ q) γ + R ω) := by
      filter_upwards [hd] with ω hω
      apply (Unified.Regular.Chain.one_add_power hq (B ω)).trans
      apply add_le_add le_rfl
      unfold B
      rw [← ENNReal.rpow_mul,show (1/a)*q = q/a by ring]
      exact (clock_interp ha ha' hg hg' hq0 le_rfl hω).trans (sublinear _ _ hγ hg')
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae e)
    rw [lintegral_add_left measurable_const,lintegral_add_left measurable_const,
      lintegral_const,lintegral_const,measure_univ,mul_one,mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.mpr
      ⟨allowance_finite hD hγ hg',hR⟩⟩
  refine ⟨hL,hi,hb,?_,condLExp_lt_top hb⟩
  apply ae_le_of_ae_le_trim (hm:=F.le r)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _)
  intro G hG _
  rw [setLIntegral_condLExp_trim (F.le r) P R hG,
    lintegral_const_mul' _ _ hL,lintegral_add_left measurable_const,
    setLIntegral_const,one_mul,trim_measurableSet_eq (F.le r) hG,
    setLIntegral_condLExp_trim (F.le r) P A hG]
  exact he G hG

end SHEUnified.Group11.Pair
