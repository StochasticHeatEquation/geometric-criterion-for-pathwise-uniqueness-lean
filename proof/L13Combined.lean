import L13Move

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh)
open OrderChain.Propagation (Simple Criterion residual)
open OrderChain.Spatial (steps additions heat heat_contract)
open OrderChain.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}

variable {c : Inputs R P} (h : Simple F q) (u : Mild R W q hd g b X c)

def gap (n j : ℕ) (i : Fin R.width) : Time P :=
  (coarse R h hd u.localData n j - c n j) i

def combined (n : ℕ) (i : Fin R.width) : Time P :=
  ∑ j ∈ Finset.range (q.N n), gap h u n j i

def exactG (R : Frame) (b : ℝ≥0 → Ω → ℝ → ℝ) (r : ℝ) (i : Fin R.width) (ω : Ω) (y : ℝ) :=
  Real.sqrt 2 * b r.toNNReal ω y * R.e i y

def rule (R : Frame) (q : Mesh P) (hd : KernelDom Q) (b : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Ω → H) (n j : ℕ) (i : Fin R.width) (r : ℝ) (ω : Ω) :=
  steps hd q n j (act (Grid.g R q.b ω n j i) (sample q X n j ω)) -
    heat hd r.toNNReal (atNode q n (j+1)) (act (exactG R b r i ω) (X r.toNNReal ω))

lemma gap_ae (n j : ℕ) (hj : j < q.N n) (i : Fin R.width) :
    ∀ᵐ r ∂volume, (r ∈ Ioc (q.time n j) (q.time n (j+1)) →
      ⇑(gap h u n j i r) =ᵐ[P] rule R q hd b X n j i r) ∧
      (r ∉ Ioc (q.time n j) (q.time n (j+1)) → gap h u n j i r = 0) := by
  let z := frozen R h hd u.localData n j hj
  have he : gap h u n j i = fixed z (atNode q n (j+1)) i - c n j i := by
    simp only [gap,coarse,Pi.sub_apply,dite_eq_left hj,z]
  rw [he]
  filter_upwards [u.formula n j hj i,Lp.coeFn_sub (fixed z (atNode q n (j+1)) i) (c n j i),
    Refinement.slab_ae (atNode q n j) (atNode q n (j+1)) ((z.mem i).toLp _)]
    with r hr hs ht
  change fixed z (atNode q n (j+1)) i r = _ at ht
  rw [hs,Pi.sub_apply,ht,node,node]
  constructor
  · intro ha
    rw [indicator_of_mem ha]
    filter_upwards [Lp.coeFn_sub ((z.mem i).toLp _) (c n j i r),
      (z.mem i).coeFn_toLp,hr] with ω hw hx hy
    rw [hw,Pi.sub_apply,hx,hy,integrand,node,node,ite_eq_left ha]
    rfl
  intro ha
  have hv : c n j i r = 0 := by
    apply Lp.ext
    refine hr.trans ?_
    filter_upwards [Lp.coeFn_zero H 2 P] with ω hw
    rw [hw,integrand,node,node,ite_eq_right ha]
    rfl
  rw [indicator_of_notMem ha,hv,sub_zero]

theorem combined_norm (n : ℕ) : variation h u n = ∑ i, ‖combined h u n i‖ ^ 2 := by
  rw [variation,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq,combined,sum_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_sum,Finset.sum_eq_single j]
  · exact (real_inner_self_eq_norm_sq _).symm
  · intro k hk hne
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    filter_upwards [gap_ae h u n j (Finset.mem_range.mp hj) i,
      gap_ae h u n k (Finset.mem_range.mp hk) i] with r hr hs
    by_cases ha : r ∈ Ioc (q.time n j) (q.time n (j+1))
    · have hb : r ∉ Ioc (q.time n k) (q.time n (k+1)) := fun h₁ => hne
        (active_unique (n:=n) (r:=r) (q:=q)
          ⟨Finset.mem_range.mp hk,h₁⟩ ⟨Finset.mem_range.mp hj,ha⟩)
      rw [hs.2 hb,inner_zero_right]
    rw [hr.2 ha,inner_zero_left]
  exact fun hj' => (hj' hj).elim

theorem combined_ae (p : Partition q) (n : ℕ) (i : Fin R.width) :
    ∀ᵐ r ∂volume, (r ∈ Ioc 0 q.horizon →
      ⇑(combined h u n i r) =ᵐ[P] rule R q hd b X n (index q n r) i r) ∧
      (r ∉ Ioc 0 q.horizon → combined h u n i r = 0) := by
  have all : ∀ᵐ r ∂volume, ∀ j, ∀ _ : j < q.N n,
      (r ∈ Ioc (q.time n j) (q.time n (j+1)) →
        ⇑(gap h u n j i r) =ᵐ[P] rule R q hd b X n j i r) ∧
      (r ∉ Ioc (q.time n j) (q.time n (j+1)) → gap h u n j i r = 0) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => gap_ae h u n j hj i
  filter_upwards [all,Lp.coeFn_fun_finsetSum (Finset.range (q.N n))
    (fun j => gap h u n j i)] with r hr hs
  unfold combined
  rw [hs]
  constructor
  · intro ha
    have hu := selected p n ha
    rw [Finset.sum_eq_single (index q n r)]
    · exact (hr _ hu.1).1 hu.2
    · intro j hj hne
      exact (hr j (Finset.mem_range.mp hj)).2 fun h' =>
        hne (active_unique ⟨Finset.mem_range.mp hj,h'⟩ hu)
    exact fun hn => (hn (Finset.mem_range.mpr hu.1)).elim
  intro ha
  refine Finset.sum_eq_zero fun j hj => (hr j (Finset.mem_range.mp hj)).2 fun h' => ?_
  exact ha (Ioc_subset_Ioc (q.grid.mem n j).1 (q.grid.mem n (j+1)).2 h')

end OrderChain.Innovations
#check OrderChain.Innovations.combined_ae
#print axioms OrderChain.Innovations.combined_norm
#print axioms OrderChain.Innovations.combined_ae
