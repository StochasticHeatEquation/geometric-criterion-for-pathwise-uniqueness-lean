import L13Cauchy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Caps
open AnyRank.Refinement
open Unified.Group16Stop
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} {W : Driver P F R}
   {x y : Ω → H}

variable {c d : Fin R.width → Time P}


variable {A : ℝ → Set Ω}

def Cuts (P : Measure Ω) (A : ℝ → Set Ω) (u v : Time P) : Prop :=
  ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, v z ω = (A z).indicator (u z) ω

lemma Cuts.le {u v u' v' : Time P} (h : Cuts P A u v) (h' : Cuts P A u' v') :
    dist v v' ≤ dist u u' := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h,h',Lp.coeFn_sub u u',Lp.coeFn_sub v v'] with z hz hz' hu hv
  rw [hu,hv,Pi.sub_apply,Pi.sub_apply]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hz,hz',Lp.coeFn_sub (u z) (u' z),Lp.coeFn_sub (v z) (v' z)] with ω ha hb hc hd
  rw [hd,hc,Pi.sub_apply,Pi.sub_apply,ha,hb]
  by_cases hω : ω ∈ A z <;> simp [hω]

lemma Cuts.cont {x y : ℕ → Time P} (hh : ∀ n, Cuts P A (x n) (y n))
    {u v : Time P} (hu : Tendsto x atTop (𝓝 u)) (hv : Tendsto y atTop (𝓝 v)) :
    Cuts P A u v := by
  obtain ⟨a,ha,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨b,hb,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hv.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr hh] with z hx hy he
  obtain ⟨j,hj,h₃⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk,h₄⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₃,h₄,ae_all_iff.mpr he] with ω hw hw' hω
  apply tendsto_nhds_unique hw'
  by_cases h : ω ∈ A z
  · rw [indicator_of_mem h]
    exact (hw.comp hk.tendsto_atTop).congr'
      (Eventually.of_forall fun n => ((hω _).trans (indicator_of_mem h _)).symm)
  rw [indicator_of_notMem h]
  exact tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => ((hω _).trans (indicator_of_notMem h _)).symm)

theorem Inputs.cuts (h : Inputs (R:=R) F t c)
    (hA : ∀ p : Sample R P F 0 t, ∃ q : Sample R P F 0 t, ∀ i, Cuts P A (input p i) (input q i)) :
    ∃ d : Fin R.width → Time P, Inputs (R:=R) F t d ∧ ∀ i, Cuts P A (c i) (d i) := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose p hp using hu
  change ∀ n, input (p n) = u n at hp
  choose q hq using fun n => hA (p n)
  have he (i) : ∃ y : Time P, Tendsto (fun n => input (q n) i) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp hl i).cauchySeq ε hε
    refine ⟨N,fun j hj k hk => lt_of_le_of_lt ((hq j i).le (hq k i)) ?_⟩
    rw [hp,hp]
    exact hN j hj k hk
  choose d hd using he
  refine ⟨d,inputs_limit (fun n => show Inputs (R:=R) F t (input (q n))
    from subset_closure ⟨q n,rfl⟩) hd,?_⟩
  intro i
  exact Cuts.cont (fun n => hq n i)
    ((tendsto_pi_nhds.mp hl i).congr' (Eventually.of_forall fun n => congrFun (hp n).symm i))
    (hd i)

end AnyRank.Caps
#print axioms AnyRank.Caps.Inputs.cuts
