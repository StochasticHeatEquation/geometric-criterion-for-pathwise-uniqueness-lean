import Unified.Local20.SingleCut

/-! Mean-square convergence and order closure for localized data on the
entire real line. The lower cutoff is a continuous parameter. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

theorem eventually_cut (hm : 0 < M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < M :=
  (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((gt_mem_nhds hm).filter_mono nhdsWithin_le_nhds)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem positive_limit (hm : 0 < M) (p : PredictableField F H)
    (U : ℝ → ℝ≥0 → Ω → ℝ → ℝ)
    (hu : ∀ ε, 0 < ε → ε < M → Positive P (view (U ε)))
    (ht : Tendsto (fun ε => energy P 0 (H - U ε)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Positive P (view H) := by
  let A := fun t ω y => max (-H t ω y) 0
  have pa : PredictableField F A :=
    (show Tail.Pred F H from p).comp (f := fun r => max (-r) 0) (by fun_prop)
  have ha : energy P 0 A ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_cut hm] with ε hε
    apply lintegral_mono_ae
    filter_upwards [hu ε hε.1 hε.2] with ω hw
    apply lintegral_mono_ae
    filter_upwards [hw] with z hz
    change ‖w 0 z * max (-view H ω z) 0‖ₑ ^ 2 ≤
      ‖w 0 z * (view H ω z - view (U ε) ω z)‖ₑ ^ 2
    simp only [w,neg_zero,zero_mul,Real.exp_zero,one_mul,Real.eNorm_eq_ofReal_abs]
    refine pow_le_pow_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (by linarith : -view H ω z ≤ -(view H ω z - view (U ε) ω z))
      (neg_le_abs _)) (abs_nonneg _)
  filter_upwards [zero_ae pa (le_antisymm ha bot_le)] with ω hw
  filter_upwards [hw] with z hz
  change max (-view H ω z) 0 = 0 at hz
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hz)

include e in
theorem limit [Countable κ] (r : Params P F a M B R c S η δ)
    (h : Solution d D M (Ioc 0 M) c W H L) (hf : energy P η H ≠ ∞)
    (U : ℝ → ℝ≥0 → Ω → ℝ → ℝ) (J : ℝ → ℝ≥0 → Ω → Conv.Space)
    (hu : ∀ ε, 0 < ε → ε < M →
      Solution d D M (Ioc ε M) c W (U ε) (J ε) ∧ energy P η (U ε) ≠ ∞) :
    Tendsto (fun ε => energy P 0 (H - U ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hr := remainder_zero a B δ hf
  have hupp := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.const_mul hr (Or.inr (show (4:ℝ≥0∞) ≠ ∞ by finiteness)))
    (Or.inr (show ‖Real.exp η‖ₑ ^ 2 ≠ ∞ by finiteness))
  simp only [mul_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_cut r.cap] with ε hε
  obtain ⟨k,hv⟩ := hu ε hε.1 hε.2
  exact (undo η P _).trans (mul_le_mul_right (estimate e r hε.1 hε.2 h k hf hv) _)

include e in
theorem solve [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (hm : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : Coefficient P B (view c))
    (hr : Supported P R (view c)) (pc : PredictableField F c)
    (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q)
    (hx : MemLp (fun ω => ((ξ ω).mass : ℝ)) 2 P)
    (hs : MemLp (fun ω => ∫ y, q ω y ∂slab) 2 P) :
    ∃ H L, ∃ U : ℝ → ℝ≥0 → Ω → ℝ → ℝ, ∃ J : ℝ → ℝ≥0 → Ω → Conv.Space,
      Solution d D M (Ioc 0 M) c (Cap.data ξ q) H L ∧
      energy P 0 H ≠ ∞ ∧ Positive P (view H) ∧
      (∀ ε, 0 < ε → ε < M → Solution d D M (Ioc ε M) c (Cap.data ξ q) (U ε) (J ε) ∧
        energy P 0 (U ε) ≠ ∞ ∧ Positive P (view (U ε))) ∧
      Tendsto (fun ε => energy P 0 (H - U ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨δ,_,hδ,η,hd⟩ := choose_discount a hm B R
  have r : Params P F a M B R c (Ioc 0 M) η δ :=
    ⟨hm,hB,hR,hb,hr,pc,measurableSet_Ioc,Subset.rfl,hd,hδ⟩
  obtain ⟨H,L,h,hf⟩ := density e d D r hξ hq hx hs
  have aux (ε : ℝ) : ∃ V N, 0 < ε → ε < M →
      Solution d D M (Ioc ε M) c (Cap.data ξ q) V N ∧ energy P η V ≠ ∞ := by
    by_cases hp : 0 < ε
    · obtain ⟨V,N,hv⟩ := density e d D
        (narrow r (measurableSet_Ioc (a := ε) (b := M)) (fun _ hz => ⟨hp.trans hz.1,hz.2⟩))
        hξ hq hx hs
      exact ⟨V,N,fun _ _ => hv⟩
    · exact ⟨H,L,fun hp' => (hp hp').elim⟩
  choose U J hu using aux
  have ht := limit e r h hf U J hu
  have hp := fun ε he hl => band_positive r hξ hq he hl (hu ε he hl).1
  refine ⟨H,L,U,J,h,plain_fin hf,positive_limit hm h.pred U hp ht,?_,ht⟩
  intro ε he hl
  exact ⟨(hu ε he hl).1,plain_fin (hu ε he hl).2,hp ε he hl⟩

end Unified.Local20.Single
