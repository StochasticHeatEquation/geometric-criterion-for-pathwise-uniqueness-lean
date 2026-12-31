import Actual.TimeCore
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

def withinTime (A : NoiseSet) : Set Block :=
  {p | (∃ a ∈ A.carrier, a.1 < (start p.val.1 p.val.2:ℝ)) ∧
       ∃ b ∈ A.carrier, (stop p.val.1 p.val.2:ℝ) < b.1}

theorem choose_grid {K U : Set Plane} (A : NoiseSet) (hc : IsCompact K)
    (ho : IsOpen U) (hu : K ⊆ U) (ht : U ⊆ timeCore A) :
    ∃ N m : ℕ, (∀ z ∈ K, home m z ∈ grid N N m) ∧
      ∀ c : Node, ∀ z ∈ K, z ∈ tile m c →
        (tile m c ⊆ U) ∧ (∀ h : 2 ≤ c.1, (⟨(m,c),h⟩ : Block) ∈ withinTime A) := by
  obtain ⟨d,hd,hne⟩ := hc.exists_thickening_subset_open ho hu
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball 0
  obtain ⟨N,hN⟩ := exists_nat_gt r
  obtain ⟨m,hm⟩ := ((rad_lim.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by positivity : 0 < d/4))).exists
  have hp : 0 < step m := by unfold step;positivity
  have hs : 2 * step m < d := by unfold rad at hm;linarith
  refine ⟨N,m,?_,?_⟩
  · intro z hz
    have hb := (Metric.mem_ball.mp (hr hz)).trans hN
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff,abs_lt] at hb
    refine home_fits hb.1.2.le ⟨by linarith,by linarith⟩ ?_
    have he : 0 < z.1 - 2*step m := by
      have h : (z.1 - 2*step m,z.2) ∈ U := hne (Metric.mem_thickening_iff.mpr
        ⟨z,hz,by simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]; constructor <;>
          constructor <;> linarith⟩)
      obtain ⟨a,ha,hat⟩ := (ht h).1
      exact (A.nonnegTime _ ha).trans_lt hat
    exact sub_pos.mp he
  intro c z hz h
  simp only [tile,mem_prod,mem_Ioc,edge_next] at h
  have near' (x : Plane) (h1 : x.1 ∈ Icc (edge m c.1) (edge m c.1 + step m))
      (h2 : x.2 ∈ Icc (edge m c.2) (edge m c.2 + step m)) : x ∈ U := by
    apply hne
    refine Metric.mem_thickening_iff.mpr ⟨z,hz,?_⟩
    simp only [mem_Icc] at h1 h2
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    constructor <;> constructor <;> linarith
  constructor
  · intro x hx
    simp only [tile,mem_prod,mem_Ioc,edge_next] at hx
    exact near' x ⟨hx.1.1.le,hx.1.2⟩ ⟨hx.2.1.le,hx.2.2⟩
  intro hf
  have h2 : z.2 ∈ Icc (edge m c.2) (edge m c.2 + step m) := ⟨h.2.1.le,h.2.2⟩
  have hL := (ht (near' (edge m c.1,z.2) ⟨le_rfl,by dsimp; linarith⟩ h2)).1
  have hR := (ht (near' (edge m c.1 + step m,z.2) ⟨by dsimp; linarith,le_rfl⟩ h2)).2
  simp only [withinTime,mem_ofPred_eq,start_eq hf,stop_eq hf,edge_next]
  exact ⟨hL,hR⟩

theorem tile_cover {K U : Set Plane} (A : NoiseSet) (hc : IsCompact K)
    (ho : IsOpen U) (hu : K ⊆ U) (ht : U ⊆ timeCore A) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Block), (∀ i, p i ∈ withinTime A) ∧
      Pairwise (fun i j => Disjoint (band (p i)).carrier (band (p j)).carrier) ∧
      K ⊆ ⋃ i, (band (p i)).carrier ∧ (⋃ i, (band (p i)).carrier) ⊆ U := by
  classical
  obtain ⟨N,m,hg,hU⟩ := choose_grid A hc ho hu ht
  let G := (grid N N m).filter (fun c => ∃ z ∈ K, z ∈ tile m c)
  let p := fun c : G => (⟨(m,c.val),(fits (Finset.mem_filter.mp c.property).1).1⟩ : Block)
  have h (c : G) : (band (p c)).carrier ⊆ U ∧ p c ∈ withinTime A := by
    obtain ⟨z,hz,hc⟩ := (Finset.mem_filter.mp c.property).2
    exact ⟨(hU _ _ hz hc).1,(hU _ _ hz hc).2 _⟩
  refine ⟨G,inferInstance,p,fun i => (h i).2,?_,?_,iUnion_subset fun i => (h i).1⟩
  · intro i j hij
    exact disjoint_left.mpr fun z hi hj => hij (Subtype.ext
      (((tile_iff m i.val z).mp hi).trans ((tile_iff m j.val z).mp hj).symm))
  intro z hz
  have he := (tile_iff m (home m z) z).mpr rfl
  exact mem_iUnion.mpr ⟨⟨home m z,Finset.mem_filter.mpr ⟨hg z hz,z,hz,he⟩⟩,he⟩

end SHEClosed.Actual.Tight
