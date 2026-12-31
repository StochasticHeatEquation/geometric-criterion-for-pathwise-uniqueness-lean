import L13Common
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R} {c : Fin R.width → Time P} {v : Ω → H}
theorem support (h : Ito R W s t c v) (i : Fin R.width) :
    ∀ᵐ r ∂volume, r ∉ Ioc (s:ℝ) (t:ℝ) → c i r = 0 := by
  obtain ⟨d,hi,_⟩ := h.approx
  obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hi i)).exists_seq_tendsto_ae
  have he (p : Sample R P F s t) :
      ∀ᵐ r ∂volume, r ∉ Ioc (s:ℝ) (t:ℝ) → input p i r = 0 := by
    let f := fun k => slab (p.time k) (p.time (k+1)) ((p.mem k i).toLp _)
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range p.N) f,ae_all_iff.mpr fun k =>
      slab_ae (p.time k) (p.time (k+1)) ((p.mem k i).toLp _)] with r hr hh hn
    change (∑ k ∈ Finset.range p.N, f k) r = 0
    rw [hr]
    apply Finset.sum_eq_zero
    intro k hk
    unfold f
    rw [hh k]
    apply indicator_of_notMem
    intro hm
    apply hn
    exact ⟨lt_of_le_of_lt (NNReal.coe_le_coe.mpr (p.first.ge.trans (p.mono (Nat.zero_le k)))) hm.1,
      hm.2.trans (NNReal.coe_le_coe.mpr ((p.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans
        p.last.le))⟩
  filter_upwards [ha,ae_all_iff.mpr fun n => he (d n)] with r hr he' hn
  exact tendsto_nhds_unique hr (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (he' (a n) hn).symm))
#print axioms support
