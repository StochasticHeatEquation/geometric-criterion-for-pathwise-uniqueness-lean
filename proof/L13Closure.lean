import L13Frozen

/- Itô integrals represented by the graph closure of elementary adapted
   sums. The same approximants converge on both sides. No orthogonality or
   isometry hypotheses are built into the definition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Refinement
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc)
set_option maxHeartbeats 280000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {R : Frame} {s t : ℝ≥0}
   {c : Fin R.width → Time P} {v : Ω → H}

structure Ito (R : Frame) (W : SheTheorem.WhiteNoise P F) (s t : ℝ≥0)
    (c : Fin R.width → Time P) (v : Ω → H) : Prop where
  right : Measurable[F t] v
  mem : MemLp v 2 P
  approx : ∃ d : ℕ → Sample R P F s t,
    (∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i))) ∧
    Tendsto (fun n => value (d n) W) atTop (𝓝 (mem.toLp _))

theorem Ito.isometry (h : Ito R W s t c v) :
    Stability.ms P v = ∑ i, ‖c i‖ ^ 2 := by
  obtain ⟨d,hi,hv⟩ := h.approx
  have he : Tendsto (fun n => ∑ i, ‖input (d n) i‖ ^ 2) atTop (𝓝 (∑ i, ‖c i‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (hi i).norm.pow _
  have e := tendsto_nhds_unique ((hv.norm.pow 2).congr'
    (Eventually.of_forall fun n => equality (d n) W)) he
  rwa [Lp.norm_toLp] at e

theorem Ito.centered (h : Ito R W s t c v) : Stability.Centered F s P v := by
  intro y hy hm
  obtain ⟨d,_,hv⟩ := h.approx
  have ho : ⟪hm.toLp _,h.mem.toLp _⟫ = 0 := by
    have he : Tendsto (fun n => ⟪hm.toLp _,value (d n) W⟫) atTop
        (𝓝 ⟪hm.toLp _,h.mem.toLp _⟫) := tendsto_const_nhds.inner hv
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (Refinement.centered (d n) W hy hm).symm))
  refine Eq.trans ?_ ho
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp,h.mem.coeFn_toLp] with ω hx hz
  rw [hx,hz]

def single (x : Frozen R P F s) (W : SheTheorem.WhiteNoise P F) (t : ℝ≥0) (ω : Ω) :=
  ∑ i, inc R W i s t ω • x.b i ω

theorem Ito.sub (h : Ito R W s t c v) (x : Frozen R P F s) (hst : s ≤ t) :
    Ito R W s t (fixed x t - c) (single x W t - v) := by
  have he : ⇑(one x W hst - h.mem.toLp _) =ᵐ[P] single x W t - v := by
    filter_upwards [Lp.coeFn_sub (one x W hst) (h.mem.toLp _),
      one_ae x W hst,h.mem.coeFn_toLp] with ω hw hx hv
    rw [hw,Pi.sub_apply,hx,hv]
    rfl
  have hm := (Lp.memLp _).ae_eq he
  refine ⟨?_,hm,?_⟩
  · have ha (i) : Measurable[F t] (fun ω => inc R W i s t ω • x.b i ω) := by
      have h₁ := Propagation.right (R:=R) W hst i
      have h₂ := (x.adapted i).mono (F.mono hst) le_rfl
      let : MeasurableSpace Ω := F t
      exact h₁.smul h₂
    have hb := h.right
    let z := fun i ω => inc R W i s t ω • x.b i ω
    change Measurable[F t] ((fun ω => ∑ i, z i ω) - v)
    let : MeasurableSpace Ω := F t
    have hu : Measurable (fun ω => ∑ i, z i ω) :=
      Finset.measurable_fun_sum Finset.univ (f:=z) (fun i _ => ha i)
    exact hu.sub hb
  obtain ⟨d,hi,hv⟩ := h.approx
  refine ⟨fun n => difference (d n) x,?_,?_⟩
  · intro i
    simp_rw [input_difference,Pi.sub_apply]
    exact tendsto_const_nhds.sub (hi i)
  have hq : hm.toLp _ = one x W hst - h.mem.toLp _ :=
    Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [hq]
  simp_rw [value_difference _ _ _ hst]
  exact tendsto_const_nhds.sub hv

end OrderChain.Refinement
#check OrderChain.Refinement.Ito.sub
#print axioms OrderChain.Refinement.Ito.centered
#print axioms OrderChain.Refinement.Ito.isometry
#print axioms OrderChain.Refinement.Ito.sub
