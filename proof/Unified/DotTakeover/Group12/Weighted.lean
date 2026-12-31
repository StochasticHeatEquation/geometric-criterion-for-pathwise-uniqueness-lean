import Unified.DotTakeover.Group12.HighCount
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.Filtration

open MeasureTheory Filter Set
noncomputable section
namespace SHEUnified.Group12.Count
universe v
variable {Ω : Type v} {m : MeasurableSpace Ω} {Q : Measure Ω}
  {B l q p : ℝ}

lemma canonical [IsProbabilityMeasure Q] {G : MeasurableSpace Ω} {f : Ω → ℝ}
    (hg : G ≤ m) (hf : Integrable f Q) : Version Q G f (Q[f | G]) := by
  refine ⟨stronglyMeasurable_condExp.measurable,integrable_condExp,?_⟩
  intro D md _ bd
  obtain ⟨b,hb⟩ := bd
  have di : Integrable (D * f) Q :=
    hf.bdd_mul (md.mono hg le_rfl).aestronglyMeasurable (.of_forall hb)
  have eq := condExp_mul_of_stronglyMeasurable_left md.stronglyMeasurable di hf
  exact (integral_condExp (f := D * f) (μ := Q) hg).symm.trans (integral_congr_ae eq)

theorem high_count_step (hb : 0 < B) (hl : 1 < l) (hq : 0 < q)
    (hcontract : Real.exp B * (2 / (1+l)) ^ q ≤ 1) (hp : q < p) (P : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        {G : MeasurableSpace Ω} (_ : G ≤ m) (U U' : Ω → ℝ)
        (_ : Measurable[G] U) (_ : Measurable[m] U')
        (_ : 0 ≤ᵐ[Q] U) (_ : 0 ≤ᵐ[Q] U'),
        Q[miss l U U' | G] ≤ᵐ[Q] (fun x => P * (1+U x) ^ (-p)) →
        Q[(fun x => charge B C (U x) * V C q (U' x)) | G] ≤ᵐ[Q]
          (fun x => 2 * V C q (U x)) := by
  obtain ⟨C,hc,step⟩ := high_count_versions.{v} hb hl hq hcontract hp P
  refine ⟨C,hc,?_⟩
  intro Ω m Q iQ G hg U U' hm hm' hu hu' tail
  have um := hm.mono hg le_rfl
  have mi : Integrable (miss l U U') Q := (integrable_const (1:ℝ)).indicator
    (measurableSet_lt hm' (measurable_const.mul um))
  exact step Q hg U U' _ _ hm hm' hu hu' (canonical hg mi)
    (canonical hg (next_int hb hc hq um hm' hu')) tail

theorem weighted_high_count (hb : 0 < B) (hl : 1 < l) (P : ℝ → ℝ) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
      ∀ (N : ℕ), 3 ≤ N →
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (G : Filtration ℕ m) (U : ℕ → Ω → ℝ) (W : Ω → ℝ),
      (∀ i, 3 ≤ i → i ≤ N → Measurable[G i] (U i)) →
      (∀ i, 3 ≤ i → i ≤ N → 0 ≤ᵐ[Q] U i) →
      Integrable W Q → 0 ≤ᵐ[Q] W →
      (∀ p : ℝ, 0 < p → ∀ i, 3 ≤ i → i < N →
        Q[miss l (U i) (U (i+1)) | G i] ≤ᵐ[Q]
          fun x => P p * (1 + U i x) ^ (-p)) →
      (∀ p : ℝ, 0 < p → Q[W | G N] ≤ᵐ[Q]
          fun x => P p * (1 + U N x) ^ (-p)) →
      (∫ x, {x | (N:ℝ)/8 < count C U N x}.indicator W x ∂Q) ≤
        K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨C,K,hc,hk,bound⟩ := weighted_high_count_versions.{v} hb hl P
  refine ⟨C,K,hc,hk,?_⟩
  intro N hn Ω m Q iQ G U W hm hu iw hw tail last
  have um (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ N) : Measurable[m] (U i) :=
    (hm _ lo hi).mono (G.le i) le_rfl
  refine bound N hn Q G (fun _ _ h => G.mono h) G.le U W
    (fun i => Q[miss l (U i) (U (i+1)) | G i]) (Q[W | G N])
    hm hu iw hw ?_ (canonical (G.le N) iw) tail last
  intro i lo lt
  have next : 3 ≤ i+1 := lo.trans (Nat.le_succ _)
  have mi : Integrable (miss l (U i) (U (i+1))) Q :=
    (integrable_const (1:ℝ)).indicator (measurableSet_lt (um _ next lt)
      (measurable_const.mul (um i lo lt.le)))
  exact canonical (G.le i) mi

end SHEUnified.Group12.Count
end
#check SHEUnified.Group12.Count.canonical
#print axioms SHEUnified.Group12.Count.canonical
#check SHEUnified.Group12.Count.high_count_step
#print axioms SHEUnified.Group12.Count.high_count_step
#check SHEUnified.Group12.Count.weighted_high_count
#print axioms SHEUnified.Group12.Count.weighted_high_count
