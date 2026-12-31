import Unified.Laplace30.Line34Fixed

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

variable {j : ℕ} {Z : ℝ≥0 → Ω → Conv.Space}

theorem envelope (b : Local16.Strong.Fixed δ.val) : ∃ j : ℕ, b.A ⊆ active j := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp (b.bounded δ.property.2)
  obtain ⟨j,hj⟩ := exists_nat_ge r
  refine ⟨j,fun y hy => ?_⟩
  have h := hr hy
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le] at h
  exact ⟨(neg_le_neg hj).trans h.1,h.2.trans hj⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem narrow_jump (hj : b.A ⊆ active j)
    (hz : Tail.Jump Conv.basis D (input R (amp34 b γ f)) 0 R (band j M) Z) :
    Tail.Jump Conv.basis D (input R (amp34 b γ f)) 0 R (bandSet b.A (Ioc 0 M)) Z := by
  refine ⟨hz.1,hz.2.1,fun i => ?_⟩
  convert hz.2.2 i using 1
  funext z
  by_cases hy : z.2.2.1 ∈ b.A
  · simp [markedSlice,SHEUnified.TriHeat.band,bandSet,Set.indicator,hy,hj hy]
  simp [markedSlice,Set.indicator,Tail.component,SHEUnified.TriHeat.input,drive,
    amp34_off b γ f _ _ hy]

omit m in
theorem narrow_drift (hj : b.A ⊆ active j) (ω : Ω) :
    vectorDrift δ R b.A M (input R (amp34 b γ f)) ω =
    vectorDrift δ R (active j) M (input R (amp34 b γ f)) ω := by
  unfold vectorDrift
  congr 1
  have he : timeSpace.restrict (Ioc 0 R ×ˢ b.A) =
      (timeSpace.restrict (Ioc 0 R ×ˢ active j)).restrict (Prod.snd ⁻¹' b.A) := by
    rw [Measure.restrict_restrict (measurable_snd b.interval.measurableSet)]
    congr 1
    ext q
    exact ⟨fun h => ⟨h.2,h.1,hj h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
  rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hy : q.2 ∉ b.A := hq
  simp [vecTest,SHEUnified.TriHeat.input,drive,amp34_off b γ f _ _ hy]

/-- One weighted fixed point supplies every earlier deterministic horizon.
The envelope j is removed from both the jump and the compensating drift. -/
theorem solve_cap (D : MarkedPRM δ P F) (b : Local16.Strong.Fixed δ.val)
    (ok : RootAux.Admissible δ.val γ) (T : ℝ≥0) (ν : FiniteMeasure ℝ) (hm : 0 < M) :
    ∃ f, (∃ η : ℝ, 0 < η ∧ Weighted P F T η f) ∧
      Capped D freeHeat T b.A M (quot34 b γ f 0) f (sourceHeat Ω ν) := by
  obtain ⟨j,hj⟩ := envelope b
  obtain ⟨f,hf,hg,hw,hv⟩ :=
    solve34 (capOp D j hm T) (capSpec D j hm T).adapt b ok (correction δ M) ν
  refine ⟨f,hw,hf.pred,field_square hf,fun R hR => ?_⟩
  rw [quot34_zero]
  let w := amp34 b γ f
  let Z := (capOp D j hm R).vector (input R w)
  have hs : ∀ t ω y, y ∉ active j → w t ω y = 0 :=
    fun t ω _ hy => amp34_off b γ f t ω fun h => hy (hj h)
  have hwR := short_field hg hR
  refine ⟨Z,narrow_jump hj (capJump D j hm hwR),?_⟩
  have hi := drive_mem MeasurableSet.univ freeHeat (scalar_mul F 1) hwR.pred
    (field_square hwR) (le_refl R)
  have hp : Theory10.Square P R (active j) (input R w) := by
    filter_upwards [hi] with ω hω
    exact hω.mono_measure (Measure.restrict_mono_set _ (show Ioc (0:ℝ≥0) R ×ˢ active j ⊆ Ioc 0 R ×ˢ (univ : Set ℝ) from fun _ h => ⟨h.1,mem_univ _⟩))
  filter_upwards [hv,cap_early D j hm hR hg,cap_drift δ M hwR.pred (amp34_nn b ok f) hs hp]
    with ω he he' hd
  have hsub := (Lp.coeFn_sub (Z R ω) (vectorDrift δ R b.A M (input R w) ω)).filter_mono
    (ae_mono (LinearInputs16.time_le R))
  filter_upwards [he.filter_mono (ae_mono (SHEUnified.TriHeat.time_le hR)),he',hd,hsub,
    (Conv.init_ae T ν).filter_mono (ae_mono (SHEUnified.TriHeat.time_le hR))] with z hz hx hδ hs' hν
  rw [hz,hs',Pi.sub_apply,mildValue,Pi.add_apply,Group16Stop.value,hν,hx,hδ,sub_eq_add_neg]
  simp only [sourceHeat,w,Z,narrow_drift hj]

end Unified.Laplace30.DualOrder.Line34
end
