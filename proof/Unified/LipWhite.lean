import Unified.ConvWalsh

/-! Stopped differences of projected Hilbert-valued Walsh integrals. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Couple

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {τ : Ω → WithTop ℝ≥0} {T t : ℝ≥0}

section
variable {H K J : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)

private theorem end_min (p : PredictableField F H) (f : LocallySquareIntegrable P H)
    (hz : ∀ s ω y, t < s → H s ω y = 0) (T : ℝ≥0) :
    localIntegral W p f T =ᵐ[P] localIntegral W p f (min t T) := by
  have h (n : ℕ) := p.isStoppingTime_energyStop n
  have g (n : ℕ) := p.memLp_energyStop (P := P) n
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) (min t T)]
    with ω hw ht hu
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have he : integralUpTo W (p.stopField (h n)) (g n) T =
      integralUpTo W (p.stopField (h n)) (g n) (min t T) := by
    unfold integralUpTo
    congr 1
    funext s ω y
    by_cases hs : s ≤ t
    · simp [timeWindow,le_min_iff,hs]
    · simp only [timeWindow,stopField,hz s ω y (lt_of_not_ge hs)]
      split_ifs <;> rfl
  rw [ht n hn.le,hu n ((WithTop.coe_le_coe.mpr (min_le_right t T)).trans hn.le),he]

omit [F.IsRightContinuous] [F.IsComplete P] in
private theorem stopped_sub (p : PredictableField F H) (q : PredictableField F K)
    (r : PredictableField F J)
    (f : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (g : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume)))
    (j : MemLp (zeroExtendField J) 2 (volume.prod (P.prod volume)))
    (he : ∀ s ω y, J s ω y = H s ω y - K s ω y) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, integralUpTo W p f T ω - integralUpTo W q g T ω =
      integralUpTo W r j T ω := by
  have eq : integralUpTo W r j T = integralUpTo W p f T - integralUpTo W q g T := by
    unfold integralUpTo predictableIntegral
    rw [← map_sub]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp j 0 T).toLp _ =
      (timeWindow_memLp f 0 T).toLp _ - (timeWindow_memLp g 0 T).toLp _
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [Pi.sub_apply,zeroExtendField,timeWindow,he]
    split_ifs <;> simp
  rw [eq]
  exact (Lp.coeFn_sub _ _).symm

omit [F.IsComplete P] in
private theorem before_mem (p : PredictableField F H) {n : ℕ} (hτ : IsStoppingTime F τ)
    (hb : ∀ ω, τ ω ≤ energyStop H n ω) :
    MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
  rw [← stopField_stopField (σ := τ) (τ := energyStop H n) hb]
  exact stopField_memLp hτ (p.memLp_energyStop n)

private theorem local_before (hτ : IsStoppingTime F τ)
    (p : PredictableField F H) (q : PredictableField F K) (r : PredictableField F J)
    (f : LocallySquareIntegrable P H) (g : LocallySquareIntegrable P K)
    (j : LocallySquareIntegrable P J)
    (he : ∀ (s : ℝ≥0) ω y, (s : WithTop ℝ≥0) ≤ τ ω → J s ω y = H s ω y - K s ω y)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω →
      localIntegral W p f T ω - localIntegral W q g T ω = localIntegral W r j T ω := by
  let σ := fun n ω => min (τ ω) (min (energyStop H n ω)
    (min (energyStop K n ω) (energyStop J n ω)))
  have a (n : ℕ) : IsStoppingTime F (σ n) := hτ.min ((p.isStoppingTime_energyStop n).min
    ((q.isStoppingTime_energyStop n).min (r.isStoppingTime_energyStop n)))
  have b (n : ℕ) := before_mem (P := P) (n := n) p (a n)
    (fun _ => (min_le_right ..).trans (min_le_left ..))
  have c (n : ℕ) := before_mem (P := P) (n := n) q (a n)
    (fun _ => (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have d (n : ℕ) := before_mem (P := P) (n := n) r (a n)
    (fun _ => (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have e (n : ℕ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
      stopField (σ n) J s ω y = stopField (σ n) H s ω y - stopField (σ n) K s ω y := by
    unfold stopField
    split_ifs with h
    · exact he s ω y (h.2.trans (min_le_left ..))
    · simp
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    (g.isLocalizingSequence q).tendsto_top, (j.isLocalizingSequence r).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (a n) (b n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q g (a n) (c n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W r j (a n) (d n) T,
    ae_all_iff.mpr fun n => stopped_sub W (p.stopField (a n)) (q.stopField (a n))
      (r.stopField (a n)) (b n) (c n) (d n) (e n) T] with ω hp hq hr hf hg hj hs ht
  have ht' := lt_mem_nhds (WithTop.coe_lt_top T)
  obtain ⟨n,hn,hk,hl⟩ := ((hp.eventually ht').and
    ((hq.eventually ht').and (hr.eventually ht'))).exists
  have hσ : (T : WithTop ℝ≥0) ≤ σ n ω := le_min ht (le_min hn.le (le_min hk.le hl.le))
  rw [hf n hσ,hg n hσ,hj n hσ,hs n]

end

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {W : WhiteNoise P F}
    {H K J : ℝ≥0 → Ω → ℝ → E} {M N L : ℝ≥0 → Ω → E}

open Tail.Scalar in
/-- A stopped difference agrees up to the stop in any direction whose two
original integrands vanish after the comparison time. -/
theorem white_before (hτ : IsStoppingTime F τ)
    {pH : Tail.Pred F H} {pK : Tail.Pred F K} {pJ : Tail.Pred F J}
    {fH : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {fK : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    {fJ : ∀ᵐ ω ∂P, Tail.clock 2 0 T J ω ≠ ∞}
    (hM : Tail.Walsh W b pH fH M) (hN : Tail.Walsh W b pK fK N)
    (hL : Tail.Walsh W b pJ fJ L) (x : E)
    (he : ∀ s ω y, inner ℝ x (J s ω y) = if (s : WithTop ℝ≥0) ≤ τ ω then
      inner ℝ x (H s ω y) - inner ℝ x (K s ω y) else 0)
    (hz : ∀ s ω y, t < s → inner ℝ x (H s ω y) = 0 ∧ inner ℝ x (K s ω y) = 0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ x (M T ω) - inner ℝ x (N T ω) = inner ℝ x (L T ω) := by
  have eq (s : ℝ≥0) (ω : Ω) (y : ℝ) (hs : (s : WithTop ℝ≥0) ≤ τ ω) :
      test 0 T J x s ω y = test 0 T H x s ω y - test 0 T K x s ω y := by
    simp only [test,timeWindow,he,ite_eq_left hs]
    split_ifs <;> simp
  have a := test_pred pH 0 T x
  have c := test_pred pK 0 T x
  have d := test_pred pJ 0 T x
  have f := test_local fH x
  have g := test_local fK x
  have j := test_local fJ x
  have ha := end_min W a f (t := t)
    (fun s ω y hs => by simp [test,timeWindow,(hz s ω y hs).1,ite_self]) T
  have hc := end_min W c g (t := t)
    (fun s ω y hs => by simp [test,timeWindow,(hz s ω y hs).2,ite_self]) T
  have hd := end_min W d j (t := t)
    (fun s ω y hs => by
      simp only [test,timeWindow,he,(hz s ω y hs).1,(hz s ω y hs).2]
      split_ifs <;> simp) T
  filter_upwards [at_time hM x T,at_time hN x T,at_time hL x T,ha,hc,hd,
    local_before W hτ a c d f g j eq (min t T)] with ω hm hn hl h₁ h₂ h₃ h₄ ht
  rw [hm,hn,hl,h₁,h₂,h₃,← mul_sub,h₄ ((WithTop.coe_le_coe.mpr (min_le_left t T)).trans ht)]

end Unified.Couple
