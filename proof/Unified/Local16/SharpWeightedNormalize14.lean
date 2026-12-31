import Unified.Local16.SharpWeightedBounds14
import Unified.DotTakeover.WindowBackward05
import Unified.ConvWalsh
import Unified.ConvStable
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace SHEG14.SharpWeighted
open Unified Unified.Tail Unified.Stable Unified.Local16.Window05
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable ι]
    {r T : ℝ≥0} {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}
    {c : Ω → ℝ} {M : ℝ≥0 → Ω → E} {W : WhiteNoise P F}
    {α : Stable.Index} {L : MarkedPRM α P F}

/-- Multiplication by a random initial factor at the deterministic cut.
The factor is used only after the cut and up to the terminal window. -/
def normalizedInput (r T : ℝ≥0) (c : Ω → ℝ) (H : ℝ≥0 → Ω → ℝ → E)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : E :=
  if s ∈ Ioc r T then c ω • H s ω y else 0

theorem normalized_pred (p : Tail.Pred F H) (hc : Measurable[F r] c) :
    Tail.Pred F (normalizedInput r T c H) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hc' : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => if r < z.1.1 then c z.1.2 else 0) :=
    (past_pred hc).comp measurable_fst
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  have he : (fun z : (ℝ≥0 × Ω) × ℝ => normalizedInput r T c H z.1.1 z.1.2 z.2) =
      (fun z : (ℝ≥0 × Ω) × ℝ => if z.1.1 ≤ T then
        (if r < z.1.1 then c z.1.2 else 0) • H z.1.1 z.1.2 z.2 else 0) := by
    ext z
    by_cases hr : r < z.1.1 <;> by_cases ht : z.1.1 ≤ T <;> simp [normalizedInput,mem_Ioc,hr,ht]
  rw [show Tail.Pred F (normalizedInput r T c H) = Measurable
    (fun z : (ℝ≥0 × Ω) × ℝ => normalizedInput r T c H z.1.1 z.1.2 z.2) from rfl,he]
  exact Measurable.ite (measurableSet_le ht measurable_const) (hc'.smul p) measurable_const

theorem normalized_le (hb : ∀ ω, |c ω| ≤ 1) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖normalizedInput r T c H s ω y‖ ≤ ‖H s ω y‖ := by
  by_cases hs : s ∈ Ioc r T
  · rw [normalizedInput,if_pos hs,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)
  · simp [normalizedInput,hs]

theorem normalized_finite (q : ℝ) (hq : 0 ≤ q) (hb : ∀ ω, |c ω| ≤ 1)
    (hf : ∀ᵐ ω ∂P, Tail.clock q r T H ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock q r T (normalizedInput r T c H) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  exact ne_top_of_le_ne_top hw (Tail.clock_mono hq (normalized_le hb) r T ω)

theorem normalized_marked_eq (x : E) :
    markedSlice (fun ω s y => inner ℝ x (normalizedInput r T c H s ω y)) r T univ =
      Jump.weightAt r (fun _ : Ω => T) c *
        markedSlice (fun ω s y => inner ℝ x (H s ω y)) r T univ := by
  ext z
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T
  · have ht : z.2.1 ∈ Ioc r T := hz.2
    simp only [markedSlice,indicator_of_mem hz,normalizedInput,if_pos ht,inner_smul_right,
      Pi.mul_apply,Jump.weightAt,ht.1,ht.2,and_self,if_true]
    ring
  · simp only [markedSlice,indicator_of_notMem hz,Pi.mul_apply,mul_zero]

theorem normalized_white_eq (x : E) :
    (fun s ω y => inner ℝ x (Tail.window r T (normalizedInput r T c H) s ω y)) =
      White.weighted (fun s ω y => inner ℝ x (Tail.window r T H s ω y))
        r (fun _ : Ω => T) c := by
  funext s ω y
  by_cases hs : s ∈ Ioc r T
  · simp [Tail.window,normalizedInput,hs,White.weighted,Unified.Local16.Window05.stopped,hs.1,hs.2,inner_smul_right]
  · simp [Tail.window,normalizedInput,hs,White.weighted,Unified.Local16.Window05.stopped]

theorem normalized_jump (j : Tail.Jump b L H r T univ M)
    (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val r T H ω ≠ ∞)
    (hc : Measurable[F r] c) (hb : ∀ ω, |c ω| ≤ 1) (hT : r ≤ T) :
    ∃ N, Tail.Jump b L (normalizedInput r T c H) r T univ N ∧
      ∀ᵐ ω ∂P, N T ω = c ω • M T ω := by
  have p' := normalized_pred (T:=T) p hc
  have hf' := normalized_finite α.val (zero_lt_one.trans α.property.1).le hb hf
  obtain ⟨N,hN⟩ := Tail.jump_exists b L p' MeasurableSet.univ hf'
  have he (i : ι) : ∀ᵐ ω ∂P, inner ℝ (b i) (N T ω) =
      inner ℝ (b i) (c ω • M T ω) := by
    have hI := Tail.Jump.scalarize j p MeasurableSet.univ hf (b i)
    have hJ := Tail.Jump.scalarize hN p' MeasurableSet.univ hf' (b i)
    have hz (z : Ω × Point) (ht : z.2.1 ≤ r) : markedSlice
      (fun ω s y => inner ℝ (b i) (H s ω y)) r T univ z = 0 :=
      indicator_of_notMem (show z.2 ∉ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T from
        fun h => ht.not_gt h.2.1) _
    have hw := Jump.mul_stop hI hz hc (C:=1) le_rfl hb
      (isStoppingTime_const F T)
    rw [normalized_marked_eq] at hJ
    filter_upwards [hJ.unique hw] with ω hω
    simpa only [min_self,inner_smul_right] using hω T
  refine ⟨N,hN,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i]

theorem normalized_walsh (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞)
    (j : Tail.Walsh W b p hf M)
    (hc : Measurable[F r] c) (hb : ∀ ω, |c ω| ≤ 1) (hT : r ≤ T) :
    ∃ N, (∃ (q : Tail.Pred F (normalizedInput r T c H))
      (hf' : ∀ᵐ ω ∂P, Tail.clock 2 r T (normalizedInput r T c H) ω ≠ ∞),
      Tail.Walsh W b q hf' N) ∧
      ∀ᵐ ω ∂P, N T ω = c ω • M T ω := by
  have p' := normalized_pred (T:=T) p hc
  have hf' := normalized_finite 2 (by norm_num) hb hf
  obtain ⟨N,hN⟩ := Tail.walsh_exists b W p' hf'
  have he (i : ι) : ∀ᵐ ω ∂P, inner ℝ (b i) (N T ω) =
      inner ℝ (b i) (c ω • M T ω) := by
    obtain ⟨hp,hl,hI⟩ := j.scalarize (b i)
    have hv := hN.scalarize (b i)
    rw [normalized_white_eq] at hv
    obtain ⟨hq,hqf,hJ⟩ := hv
    have hw := White.all_times W hp hl hc hb (isStoppingTime_const F T)
    filter_upwards [hI,hJ,hw,Tail.Walsh.zero j] with ω hI' hJ' hw' hz
    have hr := hI' r
    rw [hz r le_rfl,inner_zero_right] at hr
    have hr' : localIntegral W hp hl r ω = 0 :=
      (mul_eq_zero.mp hr.symm).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hJ' T,hw' T hT,min_self,min_eq_left hT,hr',sub_zero,inner_smul_right,hI' T]
    ring
  refine ⟨N,⟨p',hf',hN⟩,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i]

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.normalized_jump
#print axioms SHEG14.SharpWeighted.normalized_walsh
