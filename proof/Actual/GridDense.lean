import Actual.TileCover
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

theorem union_ind {I : Type} [Fintype I] (p : I → Block)
    (hd : Pairwise (fun i j => Disjoint (band (p i)).carrier (band (p j)).carrier))
    (B : NoiseSet) (hb : B.carrier = ⋃ i, (band (p i)).carrier) :
    ind B = ∑ i, ind (band (p i)) := by
  have he (A : NoiseSet) : ⇑(ind A) =ᵐ[volume] A.carrier.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [he B,Lp.coeFn_finsetSum Finset.univ (fun i => ind (band (p i))),
    ae_all_iff.mpr fun i => he (band (p i))] with x hx hx' hf
  rw [hx,hx',Finset.sum_apply]
  by_cases h : x ∈ B.carrier
  · rw [indicator_of_mem h]
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hb ▸ h : x ∈ ⋃ i, (band (p i)).carrier)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hf i,indicator_of_mem hi]
    intro j _ hj
    rw [hf j,indicator_of_notMem (show x ∉ (band (p j)).carrier from
      fun hj' => disjoint_left.mp (hd hj) hj' hi)]
  rw [indicator_of_notMem h]
  symm
  apply Finset.sum_eq_zero
  intro j _
  rw [hf j,indicator_of_notMem (show x ∉ (band (p j)).carrier from fun hj => h
    (by rw [hb];exact mem_iUnion.mpr ⟨j,hj⟩))]

theorem ind_dist (A B : NoiseSet) : dist (ind A) (ind B) ^ 2 =
    volume.real A.carrier + volume.real B.carrier -
    2 * volume.real (A.carrier ∩ B.carrier) := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [ind_inner,inter_self,inter_comm B.carrier A.carrier]
  ring

theorem grid_dense (A : NoiseSet) :
    ind A ∈ closure (Submodule.span ℝ ((ind ∘ band) '' withinTime A) : Set PlaneL) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨K,U,hK,ho,hf,ha,hu,ht,h1,h2⟩ := sandwich A (ε:=ε^2/4) (by positivity)
  obtain ⟨I,hI,p,hp,hd,hc,hb⟩ := tile_cover A hK ho hu ht
  let B : NoiseSet := ⟨⋃ i, (band (p i)).carrier,MeasurableSet.iUnion fun _ => (band _).measurable,
    fun z hz => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact (band (p i)).nonnegTime _ hi,ne_top_of_le_ne_top hf (measure_mono hb)⟩
  refine ⟨ind B,?_,?_⟩
  · rw [union_ind p hd B rfl]
    apply Submodule.sum_mem
    exact fun i _ => Submodule.subset_span ⟨p i,hp i,rfl⟩
  have hi := measureReal_mono (show K ⊆ A.carrier ∩ B.carrier from subset_inter ha hc)
    (ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left))
  have hm := measureReal_mono (show B.carrier ⊆ U from hb) hf
  nlinarith [ind_dist A B]

end SHEClosed.Actual.Tight
