import Unified.DotTakeover.SampleUpperRate
import Unified.DotTakeover.SampleUpperGridRatio
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (bigL tau)

theorem nonnegative_limsup_bound {A e : ℕ → ℝ} (hA : ∀ n, 0≤A n)
    (he : Tendsto e atTop (𝓝 0)) {C : ℝ}
    (h : ∀ᶠ n in atTop, A n ≤ C+e n) : 0≤limsup A atTop ∧ limsup A atTop≤C := by
  have hc : (atTop : Filter ℕ).IsCoboundedUnder (·≤·) A :=
    isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall hA)
  have he1 : ∀ᶠ n in atTop, e n≤1 := he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  have hb : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (fun n => C+e n) :=
    isBoundedUnder_of_eventually_le (he1.mono fun n hn => add_le_add_right hn C)
  have hev : ∀ᶠ n in atTop, A n ≤ C+1 := (h.and he1).mono fun n hn => hn.1.trans (add_le_add_right hn.2 C)
  have ha : (atTop : Filter ℕ).IsBoundedUnder (·≤·) A := isBoundedUnder_of_eventually_le hev
  have ht : Tendsto (fun n => C+e n) atTop (𝓝 C) := by simpa using (tendsto_const_nhds (x:=C)).add he
  have huv := limsup_le_limsup h hc hb
  rw [ht.limsup_eq] at huv
  refine ⟨le_limsup_of_le ha (fun b hb => ?_),huv⟩
  obtain ⟨n,hn⟩ := hb.exists
  exact (hA n).trans hn

/-- The exact order of limits in sample-upper: n first at each fixed grid,
then i→∞. The errors are allowed to depend on i, but must tend to zero
at every sufficiently large fixed i. No interchange of limits. -/
theorem sample_upper_double_limit
    {u : ℕ → ℝ} {J : ℕ → ℕ} {a b σ C K L0 : ℝ}
    (ha : 1≤a) (hb : 0≤b) (hC : 0≤C) (hK : 0≤K) (hL0 : 0≤L0)
    (hp1 : 0<b/a-a-1+σ) (hp2 : 0<1/2-b*(1-1/a))
    (hu : Tendsto u atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0<u i)
    (hgrid : ∀ᶠ i in atTop, 0<J i ∧ tau (u i)*((u i)^b)^(1-1/a)/2 ≤ (J i:ℝ)*(u i)^b ∧
      1+Real.log (J i:ℝ) ≤ L0*bigL (u i))
    (A e : ℕ → ℕ → ℝ) (hA : ∀ i n, 0≤A i n)
    (he : ∀ᶠ i in atTop, Tendsto (e i) atTop (𝓝 0))
    (hnum : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      A i n ≤ C*(1+Real.log (J i:ℝ))*((u i)^b*(tau (u i))^(-a)*(u i)^σ+Real.sqrt (u i)*tau (u i))+
        K*(1+Real.log (J i:ℝ))*(u i)^(3+b*(1-1/a))+e i n) :
    Tendsto (fun i => limsup (fun n => A i n/((J i:ℝ)*(u i)^b)) atTop) atTop (𝓝 0) := by
  obtain ⟨K0,hK0,herr⟩ := normalized_error_bound (b:=b) ha hL0
  have hsmall : ∀ᶠ i in atTop, u i≤1/2 := hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))
  let U := fun i => C*(2*L0)*(bigL (u i))^(2*a+3)*((u i)^(b/a-a-1+σ)+(u i)^(1/2-b*(1-1/a)))+K*K0*u i
  have hU : Tendsto U atTop (𝓝 0) :=
    final_rate_tendsto (A:=C*(2*L0)) (E:=K*K0) hu hpos ha hp1 hp2
  have hbound : ∀ᶠ i in atTop,
      0≤limsup (fun n => A i n/((J i:ℝ)*(u i)^b)) atTop ∧
      limsup (fun n => A i n/((J i:ℝ)*(u i)^b)) atTop≤U i := by
    filter_upwards [hpos,hsmall,hgrid,he,hnum] with i hi hi' hgi hei hni
    let D := (J i:ℝ)*(u i)^b
    have hD : 0<D := mul_pos (by exact_mod_cast hgi.1) (Real.rpow_pos_of_pos hi _)
    have hE : Tendsto (fun n => e i n/D) atTop (𝓝 0) := by simpa using hei.div_const D
    have hs := normalized_scale_bound (a:=a) (b:=b) (σ:=σ) hi ha hgi.1 hL0 hgi.2.1 hgi.2.2
    have her := herr hi hi' hgi.1 hgi.2.1 hgi.2.2
    have hnum' : ∀ᶠ n in atTop, A i n/D ≤ U i+e i n/D := by
      filter_upwards [hni] with n hn
      have h := div_le_div_of_nonneg_right hn hD.le
      rw [add_div,add_div,show C*(1+Real.log (J i:ℝ))*((u i)^b*(tau (u i))^(-a)*(u i)^σ+Real.sqrt (u i)*tau (u i))/D =
        C*((1+Real.log (J i:ℝ))*((u i)^b*(tau (u i))^(-a)*(u i)^σ+Real.sqrt (u i)*tau (u i))/D) by ring,
        show K*(1+Real.log (J i:ℝ))*(u i)^(3+b*(1-1/a))/D =
          K*((1+Real.log (J i:ℝ))*(u i)^(3+b*(1-1/a))/D) by ring] at h
      exact h.trans (by dsimp [U,D] at *; nlinarith only [mul_le_mul_of_nonneg_left hs hC,mul_le_mul_of_nonneg_left her hK])
    exact nonnegative_limsup_bound (fun n => div_nonneg (hA i n) hD.le) hE hnum'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · filter_upwards [hbound] with i hi; exact hi.1
  · filter_upwards [hbound] with i hi; exact hi.2

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.sample_upper_double_limit

