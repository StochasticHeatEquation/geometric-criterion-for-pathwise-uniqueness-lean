import Unified.Theory11.RetainedMeasure14
import Unified.Theory11.AtomicHilbertClock14
import Unified.ConvWalsh
import Unified.ConvStable

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open SheTheorem Unified Unified.Stable Unified.Tail Group13.Band Group13.Absorbing
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEG14.V8

section Powers
variable {Ω E : Type*} [NormedAddCommGroup E] {q : ℝ}

/-- Literal supremum over the closed increment window of the given process. -/
def nextPower (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) (q : ℝ) (x : Ω) : ℝ≥0∞ :=
  ⨆ s ∈ Icc r T, ‖M s x - M r x‖ₑ ^ q

theorem full_eq (M : ℝ≥0 → Ω → E) (T : ℝ≥0) (hq : 1 ≤ q) :
    supPower M T q = fun ω =>
      (⨆ s ∈ Icc (0:ℝ) (T:ℝ), ‖M s.toNNReal ω‖ₑ) ^ q := by
  funext ω
  simp only [supPower, ENNReal.iSup_rpow_of_pos (zero_lt_one.trans_le hq)]
  apply le_antisymm
  · exact iSup₂_le fun s hs => le_iSup₂_of_le (s:ℝ)
      ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr hs⟩ (by simp)
  · exact iSup₂_le fun s hs => le_iSup₂_of_le s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl

theorem next_eq (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) (hq : 1 ≤ q) :
    nextPower M r T q = fun ω => maximum r T M ω ^ q := by
  funext ω
  simp only [nextPower, maximum, ENNReal.iSup_rpow_of_pos (zero_lt_one.trans_le hq)]
  apply le_antisymm
  · exact iSup₂_le fun s hs => le_iSup₂_of_le (s:ℝ)
      ⟨NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩ (by simp)
  · exact iSup₂_le fun s hs => le_iSup₂_of_le s.toNNReal
      ⟨(Real.le_toNNReal_iff_coe_le (r.val_nonneg.trans hs.1)).mpr hs.1,
        Real.toNNReal_le_iff_le_coe.mpr hs.2⟩ le_rfl

theorem increase_constant {c C : ℝ≥0∞} (hc : c ≤ C) (x : ℝ≥0∞) :
    c * x ≤ C * x := mul_le_mul_left hc x

end Powers

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {q : ℝ}
    {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}

/-- Both bounds for one fixed integral. Differences are taken before the
conditional expectation. The two sides may be infinite. -/
def Result (P : Measure Ω) (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → E)
    (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (a q : ℝ) (C : ℝ≥0∞) : Prop :=
  C < ∞ ∧
  ((∫⁻ x, supPower M T q x ∂P) ≤ C * ∫⁻ x, clock a 0 T H x ^ (q/a) ∂P) ∧
  ∀ r : ℝ≥0, r ≤ T → ∀ᵐ x ∂P,
    condLExp (F r) P (nextPower M r T q) x ≤ C * condLExp (F r) P
      (fun w => (clock a 0 T H w - clock a 0 r H w) ^ (q/a)) x

theorem Result.of_estimates {a : ℝ} {c C : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : ∀ᵐ x ∂P, clock a 0 T H x ≠ ∞) (hc : c ≤ C) (hC : C < ∞)
    (est : Noise.Estimates P F M H T a q c) :
    Result P F M H T a q C := by
  refine ⟨hC,?_,?_⟩
  · rw [full_eq M T hq]
    exact est.1.trans (increase_constant hc _)
  · intro r hr
    rw [next_eq M r T hq]
    filter_upwards [est.difference hf hr] with x hx
    exact hx.trans (increase_constant hc _)

/-- A single constant at q=1, including all positive Poisson scales. -/
def quadraticConstant (q : ℝ) : ℝ≥0∞ := max (gaussianConstant q) 6400

theorem quadratic_lt_top (q : ℝ) : quadraticConstant q < ∞ := by
  unfold quadraticConstant
  exact max_lt ENNReal.ofReal_lt_top (ENNReal.ofNat_lt_top (n := 6400))

variable {ι : Type*} [Countable ι] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {a : Index} {S : Set Point} {R : Restricted a S P F}

/-- The supplied integral on a retained PRM is left unchanged. -/
theorem retained_bound (j : R.IsJump b H 0 T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞) (hq : 1 ≤ q) (hqa : q < a.val) :
    Result P F M H T a.val q (poissonConstant a q) := by
  apply Result.of_estimates (c := poissonConstant a q) hq hf le_rfl ENNReal.ofReal_lt_top
  refine Noise.estimates_of_tests ((j.zero h hf).mono fun x hx => hx 0 le_rfl) ?_
  exact fun _ _ _ hG => retained_event j h hf hG hq hqa

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {D : MarkedPRM a P F}

theorem white_bound {h : Pred F H} {hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞}
    (j : Walsh W b h hf M) (hq : 1 ≤ q) :
    Result P F M H T 2 q (quadraticConstant q) :=
  Result.of_estimates hq hf (le_max_left _ _) (quadratic_lt_top q) (Noise.walsh j hq)

theorem stable_bound (j : Jump b D H 0 T S M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞)
    (hS : MeasurableSet S) (hq : 1 ≤ q) (hqa : q < a.val) :
    Result P F M H T a.val q (poissonConstant a q) :=
  Result.of_estimates hq hf le_rfl ENNReal.ofReal_lt_top (Noise.jump j h hS hq hqa)

/-- A supplied process can be expressed in a different basis from the
one built by basis_exists. No joint null-set intersection over that basis
is required, including in the stable case. -/
theorem any_white {κ : Type*} {e : HilbertBasis κ ℝ E} {h : Pred F H}
    {hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞} (k : Walsh W e h hf M) (hq : 1 ≤ q) :
    Result P F M H T 2 q (quadraticConstant q) := by
  obtain ⟨s,hs,⟨b'⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨J,j⟩ := walsh_exists b' W h hf
  have hj : Walsh W b' h hf M := by
    refine ⟨k.1,k.2.1,?_⟩
    filter_upwards [j.basis_independent k,j.2.2] with x he hc i t
    rw [← he t]
    exact hc i t
  exact white_bound hj hq

theorem any_stable {κ : Type*} {e : HilbertBasis κ ℝ E}
    (j : Jump e D H 0 T S M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞)
    (hS : MeasurableSet S) (hq : 1 ≤ q) (hqa : q < a.val) :
    Result P F M H T a.val q (poissonConstant a q) := by
  obtain ⟨s,hs,⟨b'⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  exact stable_bound (j.changeBasis h hS hf b') h hf hS hq hqa

end SHEG14.V8
