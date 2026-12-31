import MPMask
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


open Unified.Group16Stop
variable {T : ℝ≥0} {σ : Ω → ℝ≥0} {W : Driver P F R}

theorem stable (hσ : IsStoppingTime F (liftTime σ))
    (c : ℕ → Fin R.width → Time P) (v : ℕ → Random P)
    (z : Fin R.width → Time P) (w : Random P)
    (hs : ∀ n, Simple W (c n) (v n))
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (z i)))
    (hv : Tendsto v atTop (𝓝 w))
    (hz : ∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, r ≤ (σ ω:ℝ) ∨ T ≤ σ ω → z i r ω = 0) :
    ∀ᵐ ω ∂P, T ≤ σ ω → w ω = 0 := by
  obtain ⟨L,hL⟩ := sweep
  choose d u hd he hu using fun n => (hs n).keep hσ (L n) T
  have hi (i : Fin R.width) : Tendsto (fun n => ‖d n i‖ ^ 2) atTop (𝓝 0) := by
    have hl := mask_loss hL (fun n => d n i) (fun n => c n i) (z i) (fun n => he n i) (hz i)
    have h' : Tendsto (fun n => ‖c n i-z i‖^2) atTop (𝓝 0) := by
      simpa using (((hc i).sub_const (z i)).norm.pow 2)
    have hl' := hl.add (h'.const_mul 2)
    rw [mul_zero,add_zero] at hl'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl'
      (fun _ => sq_nonneg _) ?_
    intro n
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have ho : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [fun n => (hd n).norm]
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have ho' : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa using ho.sqrt
  have h' := hv.sub ho'
  rw [sub_zero] at h'
  obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h').exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hu,ae_all_iff.mpr fun n => Lp.coeFn_sub (v n) (u n)]
    with ω hω he' hv' hT
  exact tendsto_nhds_unique hω (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [hv' (a n),Pi.sub_apply,he' (a n) hT,sub_self]))

#print axioms stable
