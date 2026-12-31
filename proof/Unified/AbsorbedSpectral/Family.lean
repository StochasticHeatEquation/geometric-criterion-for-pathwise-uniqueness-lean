import Unified.AbsorbedSpectral.Uniform

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
open Theory06.Vague (density)
open Theory12.HAP (localCompact mass128)
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r : ℝ≥0} {f : AbsorptionSign.Test}
  (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)

def profileOf (z : Slice) (j : Fin 2) := pairVec z.1.1 z.1.2 j
def weightOf (z : Slice) (j : Fin 2) := pairVec z.2.1 z.2.2 j

structure CutRecord (p : Ready.{v} i γ r) (x : p.w.Ω → Slice) (Q : ProbabilityMeasure Slice) : Prop where
  past : Measurable[p.w.F r] x
  law : p.w.P.map x = (Q : Measure Slice)
  read : ∀ j, ∀ᵐ a ∂p.w.P, density (read (profileOf (x a) j)) =
      (pairVec p.w.X p.w.U j r a : Measure ℝ) ∧
      weightOf (x a) j = moment (pairVec p.w.X p.w.U j r a) 128

variable {p : ℕ → Ready.{v} i γ r} {x : ∀ n, (p n).w.Ω → Slice}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}

theorem CutRecord.compact_restrict (rec : ∀ n, CutRecord (p n) (x n) (Q n))
    (lim : Tendsto Q atTop (𝓝 R)) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    ∃ (A : Set (ℝ → ℝ)) (M : ℝ) (E : ∀ n, Set (p n).w.Ω),
      localCompact A ∧ (∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M) ∧
      (∀ n, MeasurableSet[(p n).w.F r] (E n)) ∧
      (∀ n, (p n).w.P (E n) ≠ 0) ∧
      (∀ n, (p n).w.P.real (E n)ᶜ < τ/2) ∧
      ∀ n j, ∀ᵐ a ∂(p n).w.P, a ∈ E n → (p n).g j a ∈ A := by
  obtain ⟨K,hK,hKP⟩ := cut_tight lim (τ:=ENNReal.ofReal (τ/4)) (ENNReal.ofReal_pos.mpr (div_pos hτ.1 (by norm_num)))
  obtain ⟨G,hG,hKG⟩ := cut_compact_profiles hK
  obtain ⟨M,hM,hKM⟩ := cut_compact_weights hK
  let E n := x n ⁻¹' K
  have mE n : MeasurableSet[(p n).w.F r] (E n) := (rec n).past hK.isClosed.measurableSet
  have mEx n : MeasurableSet (E n) := (p n).w.F.le _ _ (mE n)
  have hsmall n : (p n).w.P (E n)ᶜ ≤ ENNReal.ofReal (τ/4) := by
    have mx := (rec n).past.mono ((p n).w.F.le _) le_rfl
    rw [show (E n)ᶜ = x n ⁻¹' Kᶜ from rfl,← Measure.map_apply mx hK.isClosed.measurableSet.compl,
      (rec n).law]
    exact hKP n
  have hpos n : (p n).w.P (E n) ≠ 0 := by
    intro hn
    have h := hsmall n
    rw [measure_compl (mEx n) (measure_ne_top _ _),hn,measure_univ,tsub_zero] at h
    have h' : ENNReal.ofReal (τ/4) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith [hτ.2])
    exact h'.not_ge h
  refine ⟨integrableLevel G M,M,E,representative_localCompact hG M,
    integrableLevel_spec,mE,hpos,fun n => ?_,?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall n)
    rw [ENNReal.toReal_ofReal (div_nonneg hτ.1.le (by norm_num))] at h
    exact h.trans_lt (by linarith [hτ.1])
  · intro n j
    filter_upwards [(rec n).read j,(p n).ag j] with a ha hg hE
    have hG := hKG (x n a) hE
    have hM := hKM (x n a) hE
    have hp : profileOf (x n a) j ∈ G := by
      fin_cases j
      · exact hG.1
      · exact hG.2
    have hY : weightOf (x n a) j ≤ M := by
      fin_cases j
      · exact hM.1
      · exact hM.2
    exact cut_in_level hp hg.1 hg.2.1 hg.2.2.symm ha.1 (ha.2 ▸ hY)

theorem family_tests (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (lim : Tendsto Q atTop (𝓝 R))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsψ : HasCompactSupport ψ)
    {ε τ : ℝ} (he : 0 < ε) (ht : τ ∈ Ioo 0 1) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ δ : ℝ≥0, (δ:ℝ)=d → ∀ hd : 0 < δ,
      ∀ n j, ((p n).law sf hf δ hd).real ((p n).testEvent (f:=f) δ ψ ε j) < τ := by
  obtain ⟨A,M,E,hA,ha,me,pe,small,mem⟩ := CutRecord.compact_restrict rec lim ht
  filter_upwards [uniform_test_actual sf hf hg ha hA hψ hsψ he (half_pos ht.1)] with d H
  intro δ hδ hd n j
  have eq := (p n).past sf hf δ hd (me n)
  have mE := (p n).w.F.le _ _ (me n)
  have hsmall := (Fixed.same_compl (P:=(p n).w.P) (Q:=(p n).law sf hf δ hd) mE eq).trans_lt (small n)
  exact Fixed.discard_cond mE (eq.trans_ne (pe n)) hsmall
    (H δ hδ hd (p n) (E n) (me n) (pe n) (mem n) j)

theorem family_tails (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (lim : Tendsto Q atTop (𝓝 R))
    {τ : ℝ} (ht : τ ∈ Ioo 0 1) :
    ∃ M > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
      ∀ n j, ((p n).law sf hf δ hd).real ((p n).tailEvent δ M j) < τ := by
  obtain ⟨A,M,E,hA,ha,me,pe,small,mem⟩ := CutRecord.compact_restrict rec lim ht
  obtain ⟨C,hC,H⟩ := uniform_tail_actual sf hf hg ha (half_pos ht.1)
  refine ⟨C,hC,?_⟩
  intro δ hd hδ n j
  have eq := (p n).past sf hf δ hd (me n)
  have mE := (p n).w.F.le _ _ (me n)
  have hsmall := (Fixed.same_compl (P:=(p n).w.P) (Q:=(p n).law sf hf δ hd) mE eq).trans_lt (small n)
  exact Fixed.discard_cond mE (eq.trans_ne (pe n)) hsmall
    (H δ hd hδ (p n) (E n) (me n) (pe n) (mem n) j)

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.CutRecord.compact_restrict
#print axioms Unified.AbsorbedSpectral.family_tests
#print axioms Unified.AbsorbedSpectral.family_tails
