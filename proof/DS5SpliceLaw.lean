import DS5OnTrace

/-! A splice test only concerns raw Poisson configurations in C.
    The map is unchanged outside C. Completion preserves the original
    cut constant L, including on smaller measurable detection cuts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable DS5.Config
open scoped NNReal ENNReal Classical
namespace DS5.Trace
set_option maxHeartbeats 1500000
variable {a : Index} {S : Set Input} {T : S → S} {W : Window a}
    {C : Set Input} {w : Input → ℝ} {L : ℝ≥0}

def RawCut (a : Index) (T : S → S) (C : Set Input) (L : ℝ≥0) : Prop :=
  ∀ B : Set Input, MeasurableSet B →
    law a ((extend T ⁻¹' B) ∩ C) ≤ (L:ℝ≥0∞) * law a B

theorem full_of_cut (edit : Edit W (extend T) C w) (test : RawCut a T C L) :
    Bound a T := by
  refine ⟨L+1,?_⟩
  intro B mb
  have sub : (extend T ⁻¹' B) ≤ᵐ[law a] (((extend T ⁻¹' B) ∩ C) ∪ B) := by
    filter_upwards [edit] with ν he
    intro h
    by_cases hc : ν ∈ C
    · exact Or.inl ⟨h,hc⟩
    · right
      change extend T ν ∈ B at h
      rw [he.1 hc] at h
      exact h
  refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.coe_add,ENNReal.coe_one,add_mul,one_mul]
  exact add_le_add (test B mb) le_rfl

theorem trace_of_cut (full : ∀ᵐ x ∂law a, x ∈ S) (mt : Measurable T)
    (causalT : ∀ t, Measurable[On S (rawCounts t),On S (rawCounts t)] T)
    (edit : Edit W (extend T) C w) (test : RawCut a T C L) :
    Assumptions a T :=
  ⟨full,mt,causalT,full_of_cut edit test⟩

theorem completed_cut (h : Assumptions a T) (test : RawCut a T C L)
    {E : Set (Sample a)} (inside : E ⊆ N a ⁻¹' C) :
    ((probLaw a).restrict E).map (lift a (extend T)) ≤ (L:ℝ≥0∞) • probLaw a := by
  refine Measure.le_iff.mpr fun D md => ?_
  rw [Measure.map_apply (meas h) md,Measure.restrict_apply ((meas h) md),smul_apply]
  have hs : probLaw a ((lift a (extend T) ⁻¹' D) ∩ E) ≤
      probLaw a ((lift a (extend T) ⁻¹' D) ∩ (N a ⁻¹' C)) :=
    measure_mono fun _ hx => ⟨hx.1,inside hx.2⟩
  refine hs.trans ?_
  obtain ⟨B,mb,e⟩ := md
  change law a ((extend T ⁻¹' D) ∩ C) ≤ (L:ℝ≥0∞) * law a D
  have eq : ((extend T ⁻¹' D) ∩ C) =ᵐ[law a] ((extend T ⁻¹' B) ∩ C) :=
    ae_eq_set_inter (map_ae h.2.2.2 e) (.refl _ _)
  rw [measure_congr eq,measure_congr e]
  exact test B mb

#print axioms RawCut
#print axioms full_of_cut
#print axioms trace_of_cut
#print axioms completed_cut
end DS5.Trace
