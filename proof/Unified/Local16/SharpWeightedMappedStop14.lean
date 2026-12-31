import Unified.Local16.SharpWeightedNormalize14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace SHEG14.SharpWeighted
open Unified Unified.Tail Unified.Stable Unified.Local16.Window05
variable {Ω E K ι κ : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [Countable κ]
    {r T : ℝ≥0} {b : HilbertBasis ι ℝ E} {e : HilbertBasis κ ℝ K}
    {H : ℝ≥0 → Ω → ℝ → E} {c : Ω → ℝ} {σ : Ω → ℝ≥0}
    {M : ℝ≥0 → Ω → E} {W : WhiteNoise P F}
    {α : Stable.Index} {L : MarkedPRM α P F}

def mappedStop (A : E →L[ℝ] K) (r T : ℝ≥0) (σ : Ω → ℝ≥0) (c : Ω → ℝ)
    (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 < s ∧ s ≤ σ ω then A (normalizedInput r T c H s ω y) else 0

theorem mappedStop_pred (A : E →L[ℝ] K) (p : Tail.Pred F H) (hc : Measurable[F r] c)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    Tail.Pred F (mappedStop A r T σ c H) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hset : MeasurableSet {z : (ℝ≥0 × Ω) × ℝ | 0 < z.1.1 ∧ z.1.1 ≤ σ z.1.2} := by
    simpa only [Set.preimage_setOf_eq,WithTop.coe_le_coe] using
      (measurable_fst (β:=ℝ) (predictable_stochasticInterval hs))
  exact Measurable.ite hset
    (A.continuous.measurable.comp (normalized_pred (T:=T) p hc)) measurable_const

theorem mappedStop_bound (A : E →L[ℝ] K) (hb : ∀ ω, |c ω| ≤ 1) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖mappedStop A r T σ c H s ω y‖ ≤ ‖A‖ * ‖H s ω y‖ := by
  by_cases hs : 0 < s ∧ s ≤ σ ω
  · rw [mappedStop,if_pos hs]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (normalized_le (r:=r) (T:=T) hb s ω y) (norm_nonneg _))
  · rw [mappedStop,if_neg hs,norm_zero]
    positivity

theorem mappedStop_clock (A : E →L[ℝ] K) (q : ℝ) (hq : 0 ≤ q)
    (hb : ∀ ω, |c ω| ≤ 1) (ω : Ω) :
    Tail.clock q r T (mappedStop A r T σ c H) ω ≤ ENNReal.ofReal ‖A‖ ^ q * Tail.clock q r T H ω := by
  have hfin := ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.ofReal_ne_top (r:=‖A‖))
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq]
  apply ENNReal.rpow_le_rpow _ hq
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mappedStop_bound A (r:=r) (T:=T) (σ:=σ) hb _ ω y)

theorem mappedStop_finite (A : E →L[ℝ] K) (q : ℝ) (hq : 0 ≤ q)
    (hb : ∀ ω, |c ω| ≤ 1) (hf : ∀ᵐ ω ∂P, Tail.clock q r T H ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock q r T (mappedStop A r T σ c H) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top) hw) (mappedStop_clock A q hq (σ:=σ) hb ω)

theorem mapped_marked_eq (A : E →L[ℝ] K) (x : K) :
    markedSlice (fun ω s y => inner ℝ x (mappedStop A r T σ c H s ω y)) r T univ =
      Jump.weightAt r σ c *
        markedSlice (fun ω s y => inner ℝ (A.adjoint x) (H s ω y)) r T univ := by
  ext z
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T
  · have ht : z.2.1 ∈ Ioc r T := hz.2
    by_cases hs : z.2.1 ≤ σ z.1
    · have hs' : 0 < z.2.1 ∧ z.2.1 ≤ σ z.1 := ⟨bot_le.trans_lt ht.1,hs⟩
      simp only [markedSlice,indicator_of_mem hz,mappedStop,if_pos ht,if_pos hs',normalizedInput,
        map_smul,inner_smul_right,Pi.mul_apply,Jump.weightAt,ht.1,hs,hs'.1,and_self,if_true,
        ContinuousLinearMap.adjoint_inner_left]
      ring
    · simp [markedSlice,indicator_of_mem hz,mappedStop,hs,Jump.weightAt,ht.1]
  · simp only [markedSlice,indicator_of_notMem hz,Pi.mul_apply,mul_zero]

theorem mapped_white_eq (A : E →L[ℝ] K) (x : K) :
    (fun s ω y => inner ℝ x (Tail.window r T (mappedStop A r T σ c H) s ω y)) =
      White.weighted (fun s ω y => inner ℝ (A.adjoint x) (Tail.window r T H s ω y))
        r σ c := by
  funext s ω y
  by_cases hs : s ∈ Ioc r T
  · by_cases hσ : s ≤ σ ω
    · simp [Tail.window,mappedStop,normalizedInput,hs,White.weighted,Unified.Local16.Window05.stopped,
        hs.1,hs.2,hσ,show 0 < s from bot_le.trans_lt hs.1,inner_smul_right,ContinuousLinearMap.adjoint_inner_left]
    · simp [Tail.window,mappedStop,hs,White.weighted,Unified.Local16.Window05.stopped,hσ,hs.1]
  · simp [Tail.window,hs,White.weighted,Unified.Local16.Window05.stopped]

theorem mapped_jump (A : E →L[ℝ] K) (j : Tail.Jump b L H r T univ M)
    (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val r T H ω ≠ ∞)
    (hc : Measurable[F r] c) (hb : ∀ ω, |c ω| ≤ 1)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    ∃ N, Tail.Jump e L (mappedStop A r T σ c H) r T univ N ∧
      ∀ᵐ ω ∂P, N T ω = c ω • A (M (min T (σ ω)) ω) := by
  have p' := mappedStop_pred (T:=T) A p hc hσ
  have hf' := mappedStop_finite A α.val (zero_lt_one.trans α.property.1).le (σ:=σ) hb hf
  obtain ⟨N,hN⟩ := Tail.jump_exists e L p' MeasurableSet.univ hf'
  have he (i : κ) : ∀ᵐ ω ∂P, inner ℝ (e i) (N T ω) =
      inner ℝ (e i) (c ω • A (M (min T (σ ω)) ω)) := by
    have hI := Tail.Jump.scalarize j p MeasurableSet.univ hf (A.adjoint (e i))
    have hJ := Tail.Jump.scalarize hN p' MeasurableSet.univ hf' (e i)
    have hz (z : Ω × Point) (ht : z.2.1 ≤ r) : markedSlice
      (fun ω s y => inner ℝ (A.adjoint (e i)) (H s ω y)) r T univ z = 0 :=
      indicator_of_notMem (show z.2 ∉ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T from
        fun h => ht.not_gt h.2.1) _
    have hw := Jump.mul_stop hI hz hc (C:=1) le_rfl hb hσ
    rw [mapped_marked_eq] at hJ
    filter_upwards [hJ.unique hw] with ω hω
    simpa only [inner_smul_right,ContinuousLinearMap.adjoint_inner_left] using hω T
  refine ⟨N,hN,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i]

theorem mapped_walsh (A : E →L[ℝ] K) (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞)
    (j : Tail.Walsh W b p hf M)
    (hc : Measurable[F r] c) (hb : ∀ ω, |c ω| ≤ 1) (hT : r ≤ T)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (hr : ∀ᵐ ω ∂P, r ≤ σ ω) :
    ∃ N, (∃ (q : Tail.Pred F (mappedStop A r T σ c H))
      (hf' : ∀ᵐ ω ∂P, Tail.clock 2 r T (mappedStop A r T σ c H) ω ≠ ∞),
      Tail.Walsh W e q hf' N) ∧
      ∀ᵐ ω ∂P, N T ω = c ω • A (M (min T (σ ω)) ω) := by
  have p' := mappedStop_pred (T:=T) A p hc hσ
  have hf' := mappedStop_finite A 2 (by norm_num) (σ:=σ) hb hf
  obtain ⟨N,hN⟩ := Tail.walsh_exists e W p' hf'
  have he (i : κ) : ∀ᵐ ω ∂P, inner ℝ (e i) (N T ω) =
      inner ℝ (e i) (c ω • A (M (min T (σ ω)) ω)) := by
    obtain ⟨hp,hl,hI⟩ := j.scalarize (A.adjoint (e i))
    have hv := hN.scalarize (e i)
    rw [mapped_white_eq] at hv
    obtain ⟨hq,hqf,hJ⟩ := hv
    have hw := White.all_times W hp hl hc hb hσ
    filter_upwards [hI,hJ,hw,Tail.Walsh.zero j,hr] with ω hI' hJ' hw' hz hσr
    have hr := hI' r
    rw [hz r le_rfl,inner_zero_right] at hr
    have hr' : localIntegral W hp hl r ω = 0 :=
      (mul_eq_zero.mp hr.symm).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hJ' T,hw' T hT,min_eq_left hσr,hr',sub_zero,inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left,hI' (min T (σ ω))]
    ring
  refine ⟨N,⟨p',hf',hN⟩,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i]

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.mapped_jump
#print axioms SHEG14.SharpWeighted.mapped_walsh
