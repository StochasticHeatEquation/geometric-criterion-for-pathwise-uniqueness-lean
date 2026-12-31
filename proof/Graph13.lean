import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Filter Topology
namespace V20.Graph
variable {ι S X Y : Type*} [Fintype ι] [MetricSpace X] [MetricSpace Y]
  {u : S → ι → X} {v : S → Y}
def PairIso (u : S → ι → X) (v : S → Y) :=
  ∀ d e, dist (v d) (v e) ^ 2 = ∑ i, dist (u d i) (u e i) ^ 2

def Represents (u : S → ι → X) (v : S → Y) (x : ι → X) (y : Y) :=
  ∃ d : ℕ → S, (∀ i, Tendsto (fun n => u (d n) i) atTop (𝓝 (x i))) ∧
    Tendsto (fun n => v (d n)) atTop (𝓝 y)

theorem pair_limit (h : PairIso u v) {A : Type*} {l : Filter A}
    {d e : A → S} {x z : ι → X}
    (hd : ∀ i, Tendsto (fun n => u (d n) i) l (𝓝 (x i)))
    (he : ∀ i, Tendsto (fun n => u (e n) i) l (𝓝 (z i))) :
    Tendsto (fun n => dist (v (d n)) (v (e n))) l
      (𝓝 (Real.sqrt (∑ i, dist (x i) (z i) ^ 2))) := by
  have a : Tendsto (fun n => ∑ i, dist (u (d n) i) (u (e n) i) ^ 2) l
      (𝓝 (∑ i, dist (x i) (z i) ^ 2)) :=
    tendsto_finsetSum _ fun i _ => ((hd i).dist (he i)).pow 2
  unfold PairIso at h
  have b := Real.continuous_sqrt.continuousAt.tendsto.comp a
  simpa only [Function.comp_def, ← h, Real.sqrt_sq dist_nonneg] using b

theorem lift [CompleteSpace Y] (h : PairIso u v) {x : ι → X} {d : ℕ → S}
    (hx : ∀ i, Tendsto (fun n => u (d n) i) atTop (𝓝 (x i))) :
    ∃ y, Represents u v x y := by
  have hf : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hs : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hc : CauchySeq (fun n => v (d n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa using pair_limit h (d := d ∘ Prod.fst) (e := d ∘ Prod.snd)
      (fun i => (hx i).comp hf) (fun i => (hx i).comp hs)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,d,hx,hy⟩

theorem isometry (h : PairIso u v) {x z : ι → X} {y w : Y}
    (hx : Represents u v x y) (hz : Represents u v z w) :
    dist y w = Real.sqrt (∑ i, dist (x i) (z i) ^ 2) := by
  obtain ⟨d,hd,hy⟩ := hx
  obtain ⟨e,he,hw⟩ := hz
  exact tendsto_nhds_unique (hy.dist hw) (pair_limit h hd he)

theorem unique (h : PairIso u v) {x : ι → X} {y w : Y}
    (hy : Represents u v x y) (hw : Represents u v x w) : y = w := by
  apply dist_eq_zero.mp
  simpa using isometry h hy hw
theorem closed {x : ι → X} {y : Y} {a : ℕ → ι → X} {b : ℕ → Y}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (x i)))
    (hb : Tendsto b atTop (𝓝 y)) (hr : ∀ n, Represents u v (a n) (b n)) :
    Represents u v x y := by
  let g := fun s => (u s, v s)
  have c : ∀ n, (a n,b n) ∈ closure (Set.range g) := by
    intro n
    obtain ⟨d,hx,hy⟩ := hr n
    have ht : Tendsto (u ∘ d) atTop (𝓝 (a n)) := tendsto_pi_nhds.mpr hx
    exact isClosed_closure.mem_of_tendsto (ht.prodMk_nhds hy)
      (Eventually.of_forall fun k => subset_closure ⟨d k,rfl⟩)
  have f : (x,y) ∈ closure (Set.range g) :=
    isClosed_closure.mem_of_tendsto
      ((show Tendsto a atTop (𝓝 x) from tendsto_pi_nhds.mpr ha).prodMk_nhds hb)
      (Eventually.of_forall c)
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp f
  choose d hd using hz
  have he : z = g ∘ d := funext fun k => (hd k).symm
  rw [he] at ht
  have hf : Tendsto (u ∘ d) atTop (𝓝 x) := (continuous_fst.tendsto (x,y)).comp ht
  have hs : Tendsto (v ∘ d) atTop (𝓝 y) := (continuous_snd.tendsto (x,y)).comp ht
  exact ⟨d,tendsto_pi_nhds.mp hf,hs⟩

omit [Fintype ι] in
theorem transport {ι' S' X' Y' : Type*} [Fintype ι'] [MetricSpace X'] [MetricSpace Y']
    {u' : S' → ι' → X'} {v' : S' → Y'}
    {a : (ι → X) → (ι' → X')} {b : Y → Y'}
    (ha : Continuous a) (hb : Continuous b)
    (step : ∀ d, Represents u' v' (a (u d)) (b (v d)))
    {x : ι → X} {y : Y} (hxy : Represents u v x y) :
    Represents u' v' (a x) (b y) := by
  obtain ⟨d,hx,hy⟩ := hxy
  have ht : Tendsto (u ∘ d) atTop (𝓝 x) := tendsto_pi_nhds.mpr hx
  exact closed (a := a ∘ u ∘ d) (b := b ∘ v ∘ d)
    (tendsto_pi_nhds.mp ((ha.tendsto _).comp ht)) ((hb.tendsto _).comp hy)
    (fun n => step (d n))

#print axioms closed
#print axioms transport
end V20.Graph
#print axioms V20.Graph.lift
#print axioms V20.Graph.isometry
#print axioms V20.Graph.unique

