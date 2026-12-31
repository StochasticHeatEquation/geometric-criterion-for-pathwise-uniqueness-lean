import Unified.DotTakeover.G04Laplace.G04GridFiniteR1
import Unified.DotTakeover.G04Laplace.G04SmoothL1R3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid
open Smooth Weights

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}

/-- Countable right-grid readouts of the actual adapted measure process.
No joint measurability of an arbitrary exceptional càdlàg version is assumed. -/
def rightState (X : Paths.Process Ω) (T : ℝ≥0) (n : ℕ) (p : ℝ≥0 × Ω) :=
  X (min T (Lock.upper n p.1)) p.2

theorem rightState_meas (ha : Adapted F X) (T : ℝ≥0) (n : ℕ) :
    Measurable (rightState X T n) := by
  intro U hU
  let k (p : ℝ≥0 × Ω) := ⌈(p.1:ℝ)*(n+1)⌉₊
  have hk : Measurable k := (measurable_coe_nnreal_real.comp measurable_fst |>.mul_const _).nat_ceil
  have he : rightState X T n ⁻¹' U =
      ⋃ i : ℕ, (k ⁻¹' {i}) ∩ (fun p : ℝ≥0 × Ω => X (min T (Lock.grid n i)) p.2) ⁻¹' U := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun hp => ⟨k p,rfl,hp⟩,by rintro ⟨i,hi,hp⟩; subst i; exact hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (hk (measurableSet_singleton _)).inter (((ha _).mono (F.le _) le_rfl).comp measurable_snd hU)

def pairKernel (w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ)) : ℝ := pair w.1 w.2.1 w.2.2

def rightPairStep (X : Paths.Process Ω) (T : ℝ≥0) (n : ℕ) :
    ((ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ)) → ℝ :=
  pairKernel ∘ (fun z => (z.2.1,rightState X T n z.1,z.2.2))

def rightPair (X : Paths.Process Ω) (T : ℝ≥0)
    (z : (ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ)) : ℝ :=
  liminf (fun n => rightPairStep X T n z) atTop

theorem rightPair_meas (ha : Adapted F X) (T : ℝ≥0) :
    Measurable (rightPair X T) := by
  have hm (n : ℕ) : Measurable (rightPairStep X T n) := by
    unfold rightPairStep
    have hmap : Measurable (fun z : (ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ) =>
        (z.2.1,rightState X T n z.1,z.2.2)) :=
      measurable_snd.fst.prodMk (((rightState_meas ha T n).comp measurable_fst).prodMk measurable_snd.snd)
    have hp : Measurable pairKernel := pair_joint_meas
    exact hp.comp hmap
  exact Measurable.liminf hm

theorem rightPair_eq {ω : Ω} (hc : IsCadlag (fun s => X s ω)) {T s : ℝ≥0} (hs : s ≤ T)
    {h : ℝ} (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    rightPair X T ((s,ω),h,ν) = pair h (X s ω) ν := by
  unfold rightPair rightPairStep pairKernel rightState
  simp only [Function.comp_apply,Prod.fst,Prod.snd]
  have hX : Tendsto (fun n => X (min T (Lock.upper n s)) ω) atTop (𝓝 (X s ω)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous s)).tendsto.comp (Lock.approach T s hs)
  exact (pair_tendsto hh (tendsto_const_nhds (x:=h)) hX
    (tendsto_const_nhds (x:=ν))).liminf_eq

def leftPairStep (X : Paths.Process Ω) (n : ℕ) :
    ((ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ)) → ℝ :=
  pairKernel ∘ (fun z => (z.2.1,X (Weights.past n z.1.1) z.1.2,z.2.2))

def leftPair (X : Paths.Process Ω)
    (z : (ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ)) : ℝ :=
  liminf (fun n => leftPairStep X n z) atTop

theorem leftPair_pred (ha : Adapted F X) :
    Measurable[F.predictable.prod inferInstance] (leftPair X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm (n : ℕ) : Measurable (leftPairStep X n) := by
    unfold leftPairStep
    have hmap : Measurable (fun z : (ℝ≥0 × Ω) × (ℝ × FiniteMeasure ℝ) =>
        (z.2.1,X (Weights.past n z.1.1) z.1.2,z.2.2)) :=
      measurable_snd.fst.prodMk (((past_pred ha n).comp measurable_fst).prodMk measurable_snd.snd)
    have hp : Measurable pairKernel := pair_joint_meas
    exact hp.comp hmap
  exact Measurable.liminf hm

theorem leftPair_eq {ω : Ω} (hc : IsCadlag (fun s => X s ω)) {s : ℝ≥0} (hs : 0 < s)
    {h : ℝ} (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    leftPair X ((s,ω),h,ν) = pair h (Function.leftLim (fun a => X a ω) s) ν := by
  unfold leftPair leftPairStep pairKernel
  simp only [Function.comp_apply,Prod.fst,Prod.snd]
  have hX := (hc.tendsto_nhdsLT_leftLim s).comp (Weights.approach hs)
  exact (pair_tendsto hh (tendsto_const_nhds (x:=h)) hX
    (tendsto_const_nhds (x:=ν))).liminf_eq

end G04.Dual.Grid
#print axioms G04.Dual.Grid.rightState_meas
#print axioms G04.Dual.Grid.rightPair_meas
#print axioms G04.Dual.Grid.rightPair_eq
#print axioms G04.Dual.Grid.leftPair_pred
#print axioms G04.Dual.Grid.leftPair_eq
