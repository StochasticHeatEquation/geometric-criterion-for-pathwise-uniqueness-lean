import Unified.Theory15.MildAfterCutKernel
import Unified.Theory11.NoiseClockV8Stopped14
import Unified.ConvPair
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Stable Unified.Tail
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace SHEG14.SignedSource
open Unified.Theory15.AfterCut
abbrev Hilbert := E 0 1
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a : ℝ≥0 → Ω → ℝ → ℝ} {α : Index}

/-- No sign or order condition on the coefficient. The target is literally
L² on the unit physical slab and the atom is its original heat kernel. -/
def noiseInput (a : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (y : ℝ) : Hilbert :=
  a v ω y • Unified.Theory15.AfterCut.atom 0 1 v y

private theorem pair_meas {E : Type*} [MeasurableSpace E]
    (F : Filtration ℝ≥0 m) (g : ℝ≥0 × ℝ → E) (hg : Measurable g) :
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g (p.1.1,p.2)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  exact hg.comp (ht.prodMk measurable_snd)

theorem atom_meas : Measurable (Function.uncurry (Unified.Theory15.AfterCut.atom 0 1)) :=
  (project_cont 0 1).measurable.comp (Conv.measurable_atom 1)

theorem input_pred (p : Pred F a) : Pred F (noiseInput a) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => a p.1.1 p.1.2 p.2) := p
  have hk : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => Unified.Theory15.AfterCut.atom 0 1 p.1.1 p.2) :=
    pair_meas (E:=Hilbert) F _ atom_meas
  exact hm.smul hk

theorem atom_bound (v : ℝ≥0) (y : ℝ) :
    ‖Unified.Theory15.AfterCut.atom 0 1 v y‖ₑ ≤ Unified.Local16.ClockRoot.heatRadius 1 := by
  refine (show ‖Unified.Theory15.AfterCut.atom 0 1 v y‖ₑ ≤ ‖Conv.atom 1 v y‖ₑ from ?_).trans
    (Unified.Local16.ClockRoot.atom_bound 1 v y)
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (project_le 0 1 _)

theorem input_clock (q : ℝ) (hq : 0 < q) (ω : Ω) :
    Tail.clock q 0 1 (noiseInput a) ω ≤
      (Unified.Local16.ClockRoot.heatRadius 1)^q * Tail.clock q 0 1 a ω := by
  have hf := ENNReal.rpow_ne_top_of_nonneg hq.le (Unified.Local16.ClockRoot.radius_fin 1)
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ hf]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hf]
  apply lintegral_mono
  intro y
  change ‖a s.toNNReal ω y • Unified.Theory15.AfterCut.atom 0 1 s.toNNReal y‖ₑ ^ q ≤ _
  rw [eNorm_smul,ENNReal.mul_rpow_of_nonneg _ _ hq.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (atom_bound s.toNNReal y) hq.le) zero_le

theorem input_finite (q : ℝ) (hq : 0 < q) (hf : ∀ᵐ ω ∂P, Tail.clock q 0 1 a ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock q 0 1 (noiseInput a) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq.le (Unified.Local16.ClockRoot.radius_fin 1)) hw)
    (input_clock q hq ω)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem stable_integral (D : MarkedPRM α P F) (p : Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞) :
    ∃ M, Tail.Jump (basis 0 1) D (noiseInput a) 0 1 univ M ∧
      (∀ q : ℝ, 1 ≤ q → q < α.val →
        SHEG14.V8.Result P F M (noiseInput a) 1 α.val q (Group13.Absorbing.poissonConstant α q)) := by
  have f := input_finite α.val (zero_lt_one.trans α.property.1) hf
  have pr := input_pred p
  obtain ⟨M,j⟩ := Tail.jump_exists (basis 0 1) D pr MeasurableSet.univ f
  exact ⟨M,j,fun _ hq hqa => SHEG14.V8.stable_bound j pr f MeasurableSet.univ hq hqa⟩

theorem white_integral (W : WhiteNoise P F) (p : Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 a ω ≠ ∞) :
    ∃ M, Tail.Walsh W (basis 0 1) (input_pred p) (input_finite 2 (by norm_num) hf) M ∧
      ∀ q : ℝ, 1 ≤ q →
        SHEG14.V8.Result P F M (noiseInput a) 1 2 q (SHEG14.V8.quadraticConstant q) := by
  obtain ⟨M,j⟩ := Tail.walsh_exists (basis 0 1) W (input_pred p) (input_finite 2 (by norm_num) hf)
  exact ⟨M,j,fun _ hq => SHEG14.V8.white_bound j hq⟩

/-- Duhamel term for every finite nonnegative source measure, including atoms
at time 1, which contribute zero to the open time slab. -/
def sourceTerm (S : FiniteMeasure (ℝ≥0 × ℝ)) : Hilbert :=
  ∫ q, Unified.Theory15.AfterCut.atom 0 1 q.1 q.2 ∂S.toMeasure

theorem source_integrable (S : FiniteMeasure (ℝ≥0 × ℝ)) :
    Integrable (fun q => Unified.Theory15.AfterCut.atom 0 1 q.1 q.2) S.toMeasure := by
  let C := (Unified.Local16.ClockRoot.heatRadius 1).toReal
  refine (integrable_const C).mono' atom_meas.aestronglyMeasurable ?_
  filter_upwards with q
  have h := atom_bound q.1 q.2
  rw [← ofReal_norm] at h
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono (Unified.Local16.ClockRoot.radius_fin 1) h

theorem source_ae (S : FiniteMeasure (ℝ≥0 × ℝ)) :
    ⇑(sourceTerm S) =ᵐ[slab 0 1] fun p => ∫ q, bracket 1 q.1 q.2 p ∂S.toMeasure := by
  have hm : Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ × ℝ) => bracket 1 z.1.1 z.1.2 z.2) := by
    unfold bracket heatKernel
    refine Measurable.ite ((measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst.fst)
      measurable_snd.fst).inter (measurableSet_lt measurable_snd.fst measurable_const))
      ?_ measurable_const
    refine Measurable.ite (measurableSet_lt measurable_const
      (measurable_snd.fst.sub (measurable_coe_nnreal_real.comp measurable_fst.fst))) ?_ measurable_const
    fun_prop
  exact (Parametric.integral_ae (source_integrable S) hm (fun q => (Unified.Theory15.AfterCut.atom_ae 0 1 q.1 q.2).symm)).symm

theorem source_dual (S : FiniteMeasure (ℝ≥0 × ℝ))
    (hs : ∀ᵐ q ∂S.toMeasure, 0 < q.1) (G : Mild.Source) :
    Inner.inner ℝ (observe 0 1 G) (sourceTerm S) = ∫ q, G.potential 1 q ∂S.toMeasure := by
  rw [sourceTerm,← integral_inner (source_integrable S)]
  apply integral_congr_ae
  filter_upwards [hs] with q hq
  rw [Unified.Theory15.AfterCut.atom_pair G (show (0:ℝ≥0) ≤ q.1 from bot_le) q.2,
    Conv.atom_pair G 1 q.1 q.2 hq]

end SHEG14.SignedSource
#print axioms SHEG14.SignedSource.stable_integral
#print axioms SHEG14.SignedSource.white_integral
#print axioms SHEG14.SignedSource.source_ae
#print axioms SHEG14.SignedSource.source_dual
