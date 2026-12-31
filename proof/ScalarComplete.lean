import BallRead

/-! Recover the scalar Walsh equation from the original Hilbert equation;
the scalar-row interface is discharged, including for random multipliers. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Past (Plane)
open Unified.Theory12 (planeNoise frame window_pred clip clip_read reads_unique reads_L2
  LocalRead local_of_clips freeImpulse free_value white_pred white_extend heat_joint)
open Unified.Theory12.DC30 (lr lr_causal clip_lr)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {ι κ : Type*} [Countable ι] [Countable κ]
    {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {σ : Ω → SignedMeasure ℝ} {X b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem lr_source (B : ℝ) (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (p : Plane) :
    ∃ H : ℝ≥0 → Ω → ℝ → ℝ, PredictableField F H ∧
      zeroExtendField H = lr 1 (act B b) (unitInput X) p := by
  let a (q : Plane) := freeImpulse 1 q.1 q.2 p * Real.sqrt 2
  have ha : Measurable a := by
    simp only [a,free_value]
    refine Measurable.mul (Measurable.ite ((measurable_const.sub measurable_fst)
      measurableSet_Ioo) ?_ measurable_const) measurable_const
    exact heat_joint (measurable_const.sub measurable_fst) measurable_const measurable_snd
  let G := fun s ω y => min B (max (unitInput b s ω y) 0) * Theory12.window 1 (unitInput X) s ω y
  have hg : PredictableField F G := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => unitInput b q.1.1 q.1.2 q.2) :=
      unit_pred pb
    have hv : Measurable (fun q : (ℝ≥0 × Ω) × ℝ =>
        Theory12.window 1 (unitInput X) q.1.1 q.1.2 q.2) := window_pred 1 (unit_pred px)
    exact (measurable_const.min (hu.max measurable_const)).mul hv
  refine ⟨_,white_pred ha hg,?_⟩
  ext z
  rw [white_extend]
  simp only [a,G,lr,act,frame,unitInput,zeroExtendField]
  split_ifs <;> ring

set_option maxHeartbeats 800000 in
theorem scalar_rows (W : WhiteNoise P F) (d : HilbertBasis κ ℝ Conv.Space)
    (hb : Coefficient P whiteCap b) (pb : Tail.Pred F (readField b)) :
    ScalarRows W d b pb := by
  intro μ X N px hf j hx
  have hu := unit_pred px
  let V (ω : Ω) (p : Plane) := X ω (p.1.toNNReal,p.2)
  have hm' : ∀ᵐ ω ∂P, Measurable (V ω) := ae_of_all _ fun ω =>
    (show Measurable (fun q : Ω × Plane => V q.1 q.2) from px.meas).comp measurable_prodMk_left
  have him : ∀ᵐ ω ∂P, MemLp (V ω) 2 slab := by
    filter_upwards [hx.mem] with ω hw
    refine hw.ae_eq ?_
    filter_upwards [slab_interior] with q hq
    simp only [V,Real.coe_toNNReal _ hq.1.le,Prod.mk.eta]
  have hi := unit_local hm' him
  have heq : unitInput V = unitInput X := by
    ext t ω y
    simp [unitInput,Theory12.window,readField,V]
  rw [heq] at hi
  have ha (k : ℕ) := clipped_raw (threshold_pos _ _).le hb pb px j hx.mild k
  filter_upwards [ae_all_iff.mpr ha] with p hp
  intro hs
  obtain ⟨H,hh,he⟩ := lr_source whiteCap pb px p
  choose Y hy hw using fun k => hp k hs
  have hm (k : ℕ) : MemLp (clip (energyStop (unitInput X) k) (zeroExtendField H)) 2
      (planeNoise P) := by
    rw [he,clip_lr]
    exact reads_L2 (hy k)
  have hl := local_of_clips hu hi hh hm
  refine ⟨H,hh,hl,EventuallyEq.of_eq he,?_⟩
  have hY (k : ℕ) : ∀ᵐ ω ∂P,
      (p.1.toNNReal : WithTop ℝ≥0) ≤ energyStop (unitInput X) k ω →
      localIntegral W hh hl p.1.toNNReal ω = Y k ω := by
    have h : LocalRead W p.1.toNNReal (localIntegral W hh hl p.1.toNNReal)
        (zeroExtendField H) := ⟨_,hh,hl,EventuallyEq.rfl,EventuallyEq.rfl⟩
    obtain ⟨Z,hz,ha'⟩ := clip_read h (by rw [he]; exact lr_causal _ _ _ _)
      (hu.isStoppingTime_energyStop k) (hm k)
    rw [he,clip_lr] at hz
    filter_upwards [ha',reads_unique hz (hy k)] with ω hw' he'
    exact fun h' => (hw' h').trans he'
  filter_upwards [ae_all_iff.mpr hw,ae_all_iff.mpr hY,(hi.isLocalizingSequence hu).tendsto_top]
    with ω hw' hY' ht
  obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top p.1.toNNReal))).exists
  exact (hw' k hk.le).trans (hY' k hk.le).symm

theorem white_from_mesh
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) 
    (gs : ∀ n, PositiveMeshes W (cut n b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  obtain ⟨s,hs,⟨d⟩⟩ := Tail.basis_exists Conv.Space
  let : Countable s := hs.to_subtype
  exact white_grid_initial d he hi hb pb
    (fun n => scalar_rows W d (cut_coeff n (threshold_pos _ _).le hb).1 (cut_pred n pb))
    gs iu ir pr hu j

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.scalar_rows
#print axioms Unified.Local20.DC30.scalar_rows
#check Unified.Local20.DC30.white_from_mesh
#print axioms Unified.Local20.DC30.white_from_mesh
