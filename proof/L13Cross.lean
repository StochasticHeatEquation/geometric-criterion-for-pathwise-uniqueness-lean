import L13Common
/- Polarization across grids with different endpoints and unrelated
   partitions, used to estimate the effect of changing observation
   times in a single stochastic convolution. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Refinement
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} (W : Driver P F R)
   {x y : Ω → H}

lemma slab_split (h : s ≤ r) (k : r ≤ t) (v : Random P) :
    slab s t v = slab s r v + slab r t v := by
  apply Lp.ext
  filter_upwards [slab_ae s t v,slab_ae s r v,slab_ae r t v,Lp.coeFn_add (slab s r v)
    (slab r t v)] with z ha hb hc hd
  rw [ha,hd,Pi.add_apply,hb,hc]
  rcases le_or_gt z (r:ℝ) with hz|hz
  · have h' := hz.trans (NNReal.coe_le_coe.mpr k)
    simp only [indicator,mem_Ioc,hz.not_gt,hz,h',and_true,false_and,ite_false,add_zero]
  have h' := (NNReal.coe_le_coe.mpr h).trans_lt hz
  simp only [indicator,mem_Ioc,hz.not_ge,hz,h',true_and,ite_false,zero_add]

lemma term_split (i : Fin R.width) (h : s ≤ r) (k : r ≤ t)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) :
    term R W i (h.trans k) x hx hm = term R W i h x hx hm +
      term R W i k x (hx.mono (F.mono h) le_rfl) hm := by
  apply Lp.ext
  filter_upwards [term_ae R W i (h.trans k) hx hm,term_ae R W i h hx hm,
    term_ae R W i k (hx.mono (F.mono h) le_rfl) hm,
    Lp.coeFn_add (term R W i h x hx hm)
      (term R W i k x (hx.mono (F.mono h) le_rfl) hm)] with ω ha hb hc hd
  simp only [hd,Pi.add_apply,ha,hb,hc,← add_smul,inc]
  congr 1
  abel

lemma term_disjoint (i j : Fin R.width) (h : s ≤ t) (k : a ≤ b) (ha : t ≤ a)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i h x hx hm,term R W j k y hy hn⟫ = 0 := by
  have h1 := (Propagation.right W h i).mono (F.mono ha) le_rfl
  have h2 := hx.mono (F.mono (h.trans ha)) le_rfl
  have h3 : Measurable[F a] (fun ω => inc R W i s t ω • x ω) := by
    let : MeasurableSpace Ω := F a
    exact h1.smul h2
  exact past_inner R W j k h3 (Coordinate.adapted_mem R W i h hx hm) hy hn

lemma slab_pair (h : s ≤ t) (v w : Random P) :
    ⟪slab s t v,slab s t w⟫ = ⟪v,w⟫ * ((t:ℝ)-s) := by
  rw [L2.inner_def]
  have he : (fun z => ⟪slab s t v z,slab s t w z⟫) =ᵐ[volume]
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => ⟪v,w⟫) := by
    filter_upwards [slab_ae s t v,slab_ae s t w] with z hz hw
    rw [hz,hw]
    by_cases h : z ∈ Ioc (s:ℝ) (t:ℝ) <;> simp [h]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),smul_eq_mul,mul_comm]

lemma common_left (i j : Fin R.width) (h : s ≤ t) (k : s ≤ b) (ha : t ≤ b)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F s] y) (hn : MemLp y 2 P) :
    ⟪term R W i h x hx hm,term R W j k y hy hn⟫ =
    if i = j then ⟪slab s t (hm.toLp _),slab s b (hn.toLp _)⟫ else 0 := by
  rw [term_split W j h ha hy hn,inner_add_right,term_disjoint W i j h ha le_rfl,add_zero,
    slab_split h ha (hn.toLp _),inner_add_right,disjoint le_rfl,add_zero,slab_pair h,
    terms_inner]
  split <;> simp

lemma cross_left (i j : Fin R.width) (h : s ≤ t) (k : a ≤ b) (ha : s ≤ a)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i h x hx hm,term R W j k y hy hn⟫ =
    if i = j then ⟪slab s t (hm.toLp _),slab a b (hn.toLp _)⟫ else 0 := by
  rcases le_total t a with hc|hc
  · rw [term_disjoint W i j h k hc,disjoint hc]
    split <;> rfl
  rw [term_split W i ha hc hx hm,inner_add_left,term_disjoint W i j ha k le_rfl,zero_add,
    slab_split ha hc (hm.toLp _),inner_add_left,disjoint le_rfl,zero_add]
  rcases le_total t b with he|he
  · exact common_left W i j hc k he _ _ _ _
  rw [real_inner_comm,common_left W j i k hc he,real_inner_comm]
  simp only [eq_comm (a:=j)]

lemma cross (i j : Fin R.width) (h : s ≤ t) (k : a ≤ b)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i h x hx hm,term R W j k y hy hn⟫ =
    if i = j then ⟪slab s t (hm.toLp _),slab a b (hn.toLp _)⟫ else 0 := by
  rcases le_total s a with ha|ha
  · exact cross_left W i j h k ha hx hm hy hn
  rw [real_inner_comm,cross_left W j i k h ha,real_inner_comm]
  simp only [eq_comm (a:=j)]

theorem cross_value (d : Sample R P F s t) (e : Sample R P F a b) :
    ⟪value d W,value e W⟫ = ∑ i, ⟪input d i,input e i⟫ := by
  simp only [value,update,component,input,sum_inner,inner_sum,cross]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

end AnyRank.Refinement
#check AnyRank.Refinement.cross_value
#print axioms AnyRank.Refinement.cross_value
