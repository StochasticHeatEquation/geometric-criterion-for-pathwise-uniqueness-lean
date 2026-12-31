import DM34Area

/-! A direct reading of the truncated coordinate equation, on the same
physical PRM and for the same process used in After. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {I : Finset ℤ} {L : Model I} {x : Theory11.State I}
    {Y : Ω → Theory11.Path I}

variable {W : Ω → Theory11.Path (sites n)} {M : Model (sites n)}
    {v : Theory11.State (sites n)} [F.IsComplete P] [F.IsRightContinuous]

theorem coordinate (h : After M N (fun _ => 0) (T+T) K (fun _ => v) W)
    (size : ∃ G, Covers P W 0 (T+T) G) (hK : 0 < K)
    (hs : CoversActive M S T) (hl : M.l = 1/(n:ℝ)) {t : ℝ≥0} (ht : t ≤ T)
    (i : sites n) :
    Mixed N S K (fun ω => residualAt v (W ω) t i) (gateAt t (block M W i)) := by
  obtain ⟨J,hj,_,_,hy⟩ := h.equation i
  have hle := ht.trans (le_self_add (a := T) (b := T))
  let hf := square_site h hK size i hj.predictable
  let hp := hj.predictable.stopped (isStoppingTime_const F t)
  let hi := stopped_memLp (isStoppingTime_const F t) hf
  let d := gated_mem h size hle i S
  have hjt := (comp_square hj hf t).trans (N.process_ae hj.predictable hf t)
  have hj₀ := (comp_square hj hf 0).trans (N.process_zero hj.predictable hf)
  refine ⟨(⟨hi.toLp _,hp.mem_closure hi⟩,d.toLp _),?_,
    (stamp_eq hle i).trans hi.coeFn_toLp.symm,d.coeFn_toLp.symm⟩
  change _ =ᵐ[P] ⇑(N.predictableIntegral hp hi - DC30.high a K • avgMap P S.area (d.toLp _))
  rw [avgMap_toLp]
  filter_upwards [hy,hjt,hj₀,
    Lp.coeFn_sub (N.predictableIntegral hp hi) (DC30.high a K • driftLp d),
    Lp.coeFn_smul (DC30.high a K) (driftLp d), (average_L2 d).coeFn_toLp] with ω e ej e₀ es ec ed
  have eq := (e t ⟨bot_le,by simpa using hle⟩).2
  rw [Mesh.drift_split a K hs ht i (h.paths ω),eq_heat hl] at eq
  simp only [residualAt,traj,Real.toNNReal_coe,driftPath,es,Pi.sub_apply,ec,Pi.smul_apply,
    smul_eq_mul]
  unfold driftLp
  rw [ed]
  change J 0 ω = 0 at e₀
  change J t ω = N.predictableIntegral hp hi ω at ej
  unfold traj at eq
  rw [eq,e₀,ej]
  ring

theorem vector_read (h : After M N (fun _ => 0) (T+T) K (fun _ => v) W)
    (size : ∃ G, Covers P W 0 (T+T) G) (hK : 0 < K)
    (hs : CoversActive M S T) (hl : M.l = 1/(n:ℝ)) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ))
    (i : sites n) :
    Mixed N S K (fun ω => traj (W ω) t i - (semigroup n t *ᵥ v) i)
      (fun s ω y => ∑ j, semigroup n (t-s) i j * gateAt t (block M W j) s ω y) := by
  refine jump_mild v ht.1 h.paths (res_meas h) (block_meas h) ?_ i
  intro j r hr
  have hr' : r.toNNReal ≤ T := by
    exact_mod_cast (show (r.toNNReal : ℝ) ≤ T by
      rw [Real.coe_toNNReal _ hr.1]; exact hr.2.trans ht.2)
  simpa only [Real.coe_toNNReal _ hr.1] using coordinate h size hK hs hl hr' j

end Unified.Laplace30.DualOrder.Mesh
