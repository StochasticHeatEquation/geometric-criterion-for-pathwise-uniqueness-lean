import CMSliceCost

/-! Walsh disintegration. We keep the same elementary grids for the joint
integral and the section integral. No pointwise representative of an L²
class is restricted to a prescribed null fiber. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

open Unified.Shift.WhiteTransport (grid_limit)
variable [F.IsComplete P] [F.IsRightContinuous]
    {H : ℝ≥0 → Sample W ν → ℝ → ℝ}

set_option maxHeartbeats 1700000 in
theorem slice_predictable (h : PredictableField (history W ν) H)
    (k : ∀ a, PredictableField F (fun t ω => H t (slice W ν a ω)))
    (hi : MemLp (zeroExtendField H) 2 (fieldMeasure (law W ν)))
    (hj : ∀ a, MemLp (zeroExtendField (fun t ω => H t (slice W ν a ω))) 2 (fieldMeasure P)) :
    ∀ᵐ a ∂ν, ∀ᵐ ω ∂P,
      predictableIntegral (driver W ν) h hi (slice W ν a ω) =
        predictableIntegral W (k a) (hj a) ω := by
  let V := driver W ν
  have hz : hi.toLp _ ∈ closure (range (GridRep.field (P:=law W ν) (F:=history W ν))) :=
    h.mem_closure hi
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose r hr using hz
  have ht : Tendsto (fun i => (r i).field) atTop (𝓝 (hi.toLp _)) := by
    simpa only [hr] using hlim
  let f := fun i => (r i).grid.productField (r i).data
  have hf (i : ℕ) : MemLp (f i) 2 (fieldMeasure (law W ν)) :=
    (r i).grid.field_memLp (r i).data
  let c := fun i => cost (f i - zeroExtendField H)
  have hm (i : ℕ) : Measurable (c i) :=
    cost_meas ((grid_meas (r i)).sub h.measurable_zeroExtend)
  obtain ⟨l,hl,hl'⟩ := cost_subseq W ν hm (fun i => cost_finite ((hf i).sub hi))
    ((cost_limit hf hi).mp ht)
  have hv := tendstoInMeasure_of_tendsto_Lp (grid_limit V (h.mem_closure hi) ht)
  obtain ⟨j,hj',hx⟩ := (hv.comp hl.tendsto_atTop).exists_seq_tendsto_ae
  let u := fun i => r (l (j i))
  have he (i : ℕ) : ⇑((u i).value V) =ᵐ[law W ν] (u i).grid.integral (u i).data V :=
    ((u i).grid.memLp_integral (u i).data V).coeFn_toLp
  filter_upwards [hl',down W ν hx,down W ν (ae_all_iff.mpr he),
    ae_all_iff.mpr fun i => slice_grid W ν (u i)] with a hc ha ha' hb
  choose b hb₁ hb₂ using hb
  let K := fun t ω => H t (slice W ν a ω)
  let g := fun i => (b i).grid.productField (b i).data
  have hg (i : ℕ) : MemLp (g i) 2 (fieldMeasure P) := (b i).grid.field_memLp (b i).data
  have hec (i : ℕ) :
      (∫⁻ ω, c (l (j i)) (slice W ν a ω) ∂P) =
        ∫⁻ ω, cost (g i - zeroExtendField K) ω ∂P := by
    refine lintegral_congr fun ω => lintegral_congr fun x => ?_
    simp only [g,ElementaryGrid.productField,Pi.sub_apply,reorder,hb₁]
    rfl
  have htb : Tendsto (fun i => (b i).field) atTop (𝓝 ((hj a).toLp _)) :=
    (cost_limit hg (hj a)).mpr ((hc.comp hj'.tendsto_atTop).congr' (Eventually.of_forall hec))
  have hy := tendstoInMeasure_of_tendsto_Lp (grid_limit W ((k a).mem_closure (hj a)) htb)
  obtain ⟨d,hd,hd'⟩ := hy.exists_seq_tendsto_ae
  have hey (i : ℕ) : ⇑((b i).value W) =ᵐ[P] (b i).grid.integral (b i).data W :=
    ((b i).grid.memLp_integral (b i).data W).coeFn_toLp
  filter_upwards [ha,ha',hd',ae_all_iff.mpr hey] with ω hω eω hdω es
  have eq (i : ℕ) : (b (d i)).value W ω = (u (d i)).value V (slice W ν a ω) :=
    (es (d i)).trans ((hb₂ (d i) ω).trans (eω (d i)).symm)
  exact tendsto_nhds_unique (hω.comp hd.tendsto_atTop)
    (hdω.congr' (Eventually.of_forall eq))

set_option maxHeartbeats 1400000 in
theorem slice_local (h : PredictableField (history W ν) H)
    (k : ∀ a, PredictableField F (fun t ω => H t (slice W ν a ω)))
    (hi : LocallySquareIntegrable (law W ν) H)
    (hj : ∀ a, LocallySquareIntegrable P (fun t ω => H t (slice W ν a ω))) :
    ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, ∀ t,
      localIntegral (driver W ν) h hi t (slice W ν a ω) =
        localIntegral W (k a) (hj a) t ω := by
  let V := driver W ν
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hs (n : ℕ) (t : ℝ≥0) :
      ∀ᵐ a ∂ν, ∀ᵐ ω ∂P,
      integralUpTo V (h.stopField (h.isStoppingTime_energyStop n))
        (h.memLp_energyStop n) t (slice W ν a ω) =
      integralUpTo W ((k a).stopField ((k a).isStoppingTime_energyStop n))
        ((k a).memLp_energyStop n) t ω :=
    slice_predictable W ν ((h.stopField (h.isStoppingTime_energyStop n)).timeWindow 0 t)
      (fun a => ((k a).stopField ((k a).isStoppingTime_energyStop n)).timeWindow 0 t)
      (timeWindow_memLp (h.memLp_energyStop n) 0 t)
      (fun a => timeWindow_memLp ((k a).memLp_energyStop n) 0 t)
  have he (t : ℝ≥0) : ∀ᵐ a ∂ν, ∀ᵐ ω ∂P,
      localIntegral V h hi t (slice W ν a ω) = localIntegral W (k a) (hj a) t ω := by
    filter_upwards [ae_all_iff.mpr fun n => hs n t,
      down W ν (ae_all_iff.mpr fun n => (localIntegral_spec V h hi).1.2 n t)] with a ha hu
    filter_upwards [ae_all_iff.mpr ha,hu,((hj a).isLocalizingSequence (k a)).tendsto_top,
      ae_all_iff.mpr fun n => (localIntegral_spec W (k a) (hj a)).1.2 n t] with ω hw hx ht hy
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have eq := (hx n).trans ((hw n).trans (hy n).symm)
    have hn' : (t : WithTop ℝ≥0) ≤ energyStop H n (slice W ν a ω) := hn.le
    rw [stoppedProcess_eq_of_le hn',stoppedProcess_eq_of_le hn.le] at eq
    exact eq
  filter_upwards [ae_all_iff.mpr fun i => he (q i)] with a h₁
  filter_upwards [ae_all_iff.mpr h₁] with ω h₂
  exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec V h hi).1.1 (slice W ν a ω))
    ((localIntegral_spec W (k a) (hj a)).1.1 ω) (funext h₂))

theorem up_local (h : PredictableField (history W ν) H)
    (hj : ∀ a, LocallySquareIntegrable P (fun t ω => H t (slice W ν a ω))) :
    LocallySquareIntegrable (law W ν) H := by
  intro t
  have hm := (h.measurable_pathEnergy t).mono ((history W ν).le t) le_rfl
  apply up W ν (hm (measurableSet_singleton ∞).compl)
  exact ae_of_all _ fun a => hj a t

end DotCM.Mix
#check @DotCM.Mix.slice_predictable
#print axioms DotCM.Mix.slice_predictable
#check @DotCM.Mix.slice_local
#print axioms DotCM.Mix.slice_local
#check @DotCM.Mix.up_local
#print axioms DotCM.Mix.up_local
