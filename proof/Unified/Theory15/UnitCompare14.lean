import Unified.Theory15.UnitProcess14

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {M N : ℝ≥0 → Ω → V}


open Unified.Local16.ClockRoot (Driver)

variable {d : Driver P F a} {U U' : ℝ≥0 → Ω → ℝ → V}


private theorem pair_meas_raw {E : Type*} [MeasurableSpace E]
    (F : Filtration ℝ≥0 m) (g : ℝ≥0 × ℝ → E) (hg : Measurable g) :
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g (p.1.1,p.2)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  exact hg.comp (ht.prodMk measurable_snd)

theorem raw_pred (hp : Tail.Pred F H) : Tail.Pred F (raw H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) := hp
  have hg : Measurable (fun q : ℝ≥0 × ℝ => project 0 1 (Conv.atom 1 q.1 q.2)) :=
    (project_cont 0 1).measurable.comp (Conv.measurable_atom 1)
  exact hm.smul (pair_meas_raw (E:=V) F _ hg)

/-- When an unweighted convolution is already available, its original
process agrees with the weighted one after multiplication at all times. -/
theorem compare_raw (hp : Tail.Pred F H)
    (fr : ∀ᵐ ω ∂P, Tail.clock a 0 1 (raw H) ω ≠ ∞)
    (fw : ∀ᵐ ω ∂P, Tail.clock a 0 1 (input H) ω ≠ ∞)
    (j : Realizes d (input H) M) (k : Realizes d (raw H) N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = weightOp (N t ω) := by
  have hc (g : V) : ∀ᵐ ω ∂P, ∀ t, Inner.inner ℝ g (M t ω) = Inner.inner ℝ g (weightOp (N t ω)) := by
    cases d with
    | white W =>
      obtain ⟨_,_,j⟩ := j
      obtain ⟨_,_,k⟩ := k
      have he : (fun s ω y => Inner.inner ℝ (weightOp.adjoint g)
          (Tail.window 0 1 (raw H) s ω y)) =
          fun s ω y => Inner.inner ℝ g (Tail.window 0 1 (input H) s ω y) := by
        funext s ω y
        rw [ContinuousLinearMap.adjoint_inner_left]
        unfold Tail.window
        split_ifs
        · rw [input_eq]
        · rw [map_zero]
      have hk := k.scalarize (weightOp.adjoint g)
      rw [he] at hk
      obtain ⟨_,_,ha⟩ := hk
      obtain ⟨_,_,hb⟩ := j.scalarize g
      filter_upwards [ha,hb] with ω hx hy t
      have hv := hx t
      rw [ContinuousLinearMap.adjoint_inner_left] at hv
      exact (hy t).trans hv.symm
    | @marked δ D =>
      change Tail.Jump (AfterCut.basis 0 1) D (input H) 0 1 univ M at j
      change Tail.Jump (AfterCut.basis 0 1) D (raw H) 0 1 univ N at k
      have hi := j.scalarize (inputs hp).2.1 MeasurableSet.univ fw g
      have hk := k.scalarize (raw_pred hp) MeasurableSet.univ fr (weightOp.adjoint g)
      simp only [ContinuousLinearMap.adjoint_inner_left,input_eq] at hk
      exact hi.unique hk
  filter_upwards [ae_all_iff.mpr fun i => hc (AfterCut.basis 0 1 i)] with ω hw t
  apply (AfterCut.basis 0 1).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i t]

theorem physical_raw (hp : Tail.Pred F H)
    (fr : ∀ᵐ ω ∂P, Tail.clock a 0 1 (raw H) ω ≠ ∞)
    (fw : ∀ᵐ ω ∂P, Tail.clock a 0 1 (input H) ω ≠ ∞)
    (j : Realizes d (input H) M) (k : Realizes d (raw H) N) :
    ∀ᵐ ω ∂P, physical M ω =ᵐ[Q] ⇑(N 1 ω) := by
  filter_upwards [compare_raw hp fr fw j k] with ω hw
  filter_upwards [output_ae M ω,weightOp_ae (N 1 ω),multiplier_pos] with p he ht hp'
  apply mul_left_cancel₀ hp'.ne'
  change output M ω p = _
  rw [he,hw 1,ht]


end Unified.Theory15.UnitNoise14
