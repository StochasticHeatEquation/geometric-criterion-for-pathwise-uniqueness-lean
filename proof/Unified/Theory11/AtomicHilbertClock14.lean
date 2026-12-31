import Unified.DotTakeover.V21Noise.Base
import Unified.TailInterface
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Group 14. Extended nonnegative moments in the original filtration.
The event tests do not require an integrable right hand side. -/
open MeasureTheory Set Filter SheTheorem Unified.Stable Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace SHEG14.Noise

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem conditional_of_tests {B : MeasurableSpace Ω} (hB : B ≤ m)
    {X Y : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (test : ∀ G, MeasurableSet[B] G →
      (∫⁻ ω in G, X ω ∂P) ≤ C * ∫⁻ ω in G, Y ω ∂P) :
    ∀ᵐ ω ∂P, condLExp B P X ω ≤ C * condLExp B P Y ω := by
  change condLExp B P X ≤ᵐ[P] (fun ω => C * condLExp B P Y ω)
  apply ae_le_of_ae_le_trim (hm := hB)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim hB)
    (measurable_condLExp B P X)
  intro G hG _
  rw [lintegral_const_mul C (measurable_condLExp B P Y),
    setLIntegral_condLExp_trim hB P X hG, setLIntegral_condLExp_trim hB P Y hG]
  exact test G hG

variable {E : Type*} [NormedAddCommGroup E] {r T : ℝ≥0}
  {M : ℝ≥0 → Ω → E} {H : ℝ≥0 → Ω → ℝ → E} {q : ℝ}

def Estimates (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (M : ℝ≥0 → Ω → E) (H : ℝ≥0 → Ω → ℝ → E)
    (T : ℝ≥0) (a q : ℝ) (C : ℝ≥0∞) : Prop :=
  ((∫⁻ ω, (⨆ s ∈ Icc (0:ℝ) (T:ℝ), ‖M s.toNNReal ω‖ₑ) ^ q ∂P) ≤
    C * ∫⁻ ω, clock a 0 T H ω ^ (q/a) ∂P) ∧
  ∀ r : ℝ≥0, r ≤ T → ∀ᵐ ω ∂P,
    condLExp (F r) P (fun ξ => maximum r T M ξ ^ q) ω ≤
      C * condLExp (F r) P (fun ξ => clock a r T H ξ ^ (q/a)) ω

theorem split_clock (a : ℝ) (hr : r ≤ T) (ω : Ω) :
    clock a 0 T H ω = clock a 0 r H ω + clock a r T H ω := by
  have h0 : ((0:ℝ≥0):ℝ) ≤ r := NNReal.coe_nonneg _
  unfold clock
  rw [← Ioc_union_Ioc_eq_Ioc h0 (NNReal.coe_le_coe.mpr hr),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem Estimates.difference {a : ℝ} {C : ℝ≥0∞} (h : Estimates P F M H T a q C)
    (hf : ∀ᵐ ω ∂P, clock a 0 T H ω ≠ ∞) (hr : r ≤ T) :
    ∀ᵐ ω ∂P, condLExp (F r) P (fun ξ => maximum r T M ξ ^ q) ω ≤
      C * condLExp (F r) P (fun ξ => (clock a 0 T H ξ - clock a 0 r H ξ) ^ (q/a)) ω := by
  have e : (fun ξ => (clock a 0 T H ξ - clock a 0 r H ξ) ^ (q/a)) =ᵐ[P]
      fun ξ => clock a r T H ξ ^ (q/a) := by
    filter_upwards [hf] with ω hw
    rw [split_clock a hr ω] at hw ⊢
    rw [ENNReal.add_sub_cancel_left (ENNReal.add_ne_top.mp hw).1]
  filter_upwards [h.2 r hr, condLExp_congr_ae (mΩ:=F r) e] with ω hb he
  rw [he]
  exact hb

theorem estimates_of_tests {a : ℝ} {C : ℝ≥0∞} (hz : ∀ᵐ ω ∂P, M 0 ω = 0)
    (test : ∀ r : ℝ≥0, r ≤ T → ∀ G, MeasurableSet[F r] G →
      (∫⁻ ω in G, maximum r T M ω ^ q ∂P) ≤
        C * ∫⁻ ω in G, clock a r T H ω ^ (q/a) ∂P) :
    Estimates P F M H T a q C := by
  constructor
  · have h := test 0 bot_le univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hz] with ω hw
    simp [maximum, hw]
  · intro r hr
    exact conditional_of_tests (F.le r) (test r hr)

variable {ι : Type*} [Countable ι] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [F.IsComplete P] [F.IsRightContinuous] {b : HilbertBasis ι ℝ E}
  {W : WhiteNoise P F} {p : Pred F H}
  {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞}
  {α : Index} {D : MarkedPRM α P F} {S : Set Point}

theorem walsh_events (j : Walsh W b p hf M)
    {G : Set Ω} (hG : MeasurableSet[F r] G) (hq : 1 ≤ q) :
    (∫⁻ ω in G, maximum r T M ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω in G, clock 2 r T H ω ^ (q/2) ∂P := by
  obtain ⟨N, k⟩ := walsh_exists b W p (clock_window_finite hf r)
  have he : maximum r T N =ᵐ[P] maximum r T M := by
    filter_upwards [j.increments k] with ω hw
    have ha := congrFun (maximum_after M r T) ω
    simpa only [maximum, hw] using ha
  have hqeq : (fun ω => maximum r T N ω ^ q) =ᵐ[P.restrict G]
      (fun ω => maximum r T M ω ^ q) := ae_restrict_of_ae (he.pow_const q)
  rw [← lintegral_congr_ae hqeq]
  exact k.gaussian_maximal_clock hG hq

theorem walsh (j : Walsh W b p hf M) (hq : 1 ≤ q) :
    Estimates P F M H T 2 q (ENNReal.ofReal (gaussConst q)) := by
  refine estimates_of_tests (j.zero.mono fun ω hw => hw 0 le_rfl) ?_
  exact fun _ _ _ hG => walsh_events j hG hq

theorem jump (j : Jump b D H 0 T S M) (hp : Pred F H) (hS : MeasurableSet S)
    (hq : 1 ≤ q) (hqa : q < α.val) :
    Estimates P F M H T α.val q
      (ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q)) := by
  refine estimates_of_tests (j.zero.mono fun ω hw => hw 0 le_rfl) ?_
  exact fun _ _ _ hG => j.local_moment hp hS hG hq hqa

theorem walsh_exists_estimates (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F)
    (hp : Pred F H) (hfin : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∃ M, Walsh W b hp hfin M ∧ ∀ q : ℝ, 1 ≤ q →
      Estimates P F M H T 2 q (ENNReal.ofReal (gaussConst q)) := by
  obtain ⟨M, j⟩ := walsh_exists b W hp hfin
  exact ⟨M, j, fun _ hq => walsh j hq⟩

theorem jump_exists_estimates (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (hp : Pred F H) (hS : MeasurableSet S)
    (hfin : ∀ᵐ ω ∂P, clock α.val 0 T H ω ≠ ∞) :
    ∃ M, Jump b D H 0 T S M ∧ ∀ q : ℝ, 1 ≤ q → q < α.val →
      Estimates P F M H T α.val q
        (ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q)) := by
  obtain ⟨M, j⟩ := jump_exists b D hp hS hfin
  exact ⟨M, j, fun _ hq hqa => jump j hp hS hq hqa⟩

theorem walsh_hilbert (W : WhiteNoise P F) (hp : Pred F H)
    (hfin : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∃ (s : Set E) (_ : s.Countable) (b : HilbertBasis s ℝ E) (M : ℝ≥0 → Ω → E), Walsh W b hp hfin M ∧
      ∀ q : ℝ, 1 ≤ q → Estimates P F M H T 2 q (ENNReal.ofReal (gaussConst q)) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  let : Countable s := hs.to_subtype
  exact ⟨s,hs,b,walsh_exists_estimates b W hp hfin⟩

theorem jump_hilbert (D : MarkedPRM α P F) (hp : Pred F H) (hS : MeasurableSet S)
    (hfin : ∀ᵐ ω ∂P, clock α.val 0 T H ω ≠ ∞) :
    ∃ (s : Set E) (_ : s.Countable) (b : HilbertBasis s ℝ E) (M : ℝ≥0 → Ω → E), Jump b D H 0 T S M ∧
      ∀ q : ℝ, 1 ≤ q → q < α.val → Estimates P F M H T α.val q
        (ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q)) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  let : Countable s := hs.to_subtype
  exact ⟨s,hs,b,jump_exists_estimates b D hp hS hfin⟩

end SHEG14.Noise
