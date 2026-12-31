import MPStep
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


variable {W : Driver P F R} {c d : Fin R.width → Time P} {v w : Random P}
  {A E : Set Ω} {q : ℝ≥0}

def Post (q : ℝ≥0) (A : Set Ω) (x y : Time P) : Prop :=
  ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, y r ω = ({z | (q:ℝ) < r ∧ z ∈ A} : Set Ω).indicator (x r) ω

lemma post_zero (q : ℝ≥0) (A : Set Ω) : Post (P:=P) q A 0 0 := by
  filter_upwards [Lp.coeFn_zero (Random P) 2 volume] with r hr
  filter_upwards [Lp.coeFn_zero H 2 P] with ω hw
  rw [hr]
  simp [indicator,hw]

lemma post_sub {x x' y y' : Time P} (h : Post q A x x') (k : Post q A y y') :
    Post q A (x-y) (x'-y') := by
  filter_upwards [h,k,Lp.coeFn_sub x y,Lp.coeFn_sub x' y'] with r hr kr h₁ h₂
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply]
  filter_upwards [hr,kr,Lp.coeFn_sub (x r) (y r),Lp.coeFn_sub (x' r) (y' r)] with ω hx hy e e'
  rw [e',Pi.sub_apply,hx,hy]
  simp only [indicator,e,Pi.sub_apply]
  split <;> simp

lemma box_read (x : Coef P F s) (t : ℝ≥0) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, x.box t r ω =
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => x.x ω) r := by
  filter_upwards [slab_ae s t (x.mem.toLp _)] with r hr
  unfold Coef.box
  rw [hr]
  filter_upwards [x.mem.coeFn_toLp,Lp.coeFn_zero H 2 P] with ω hx hz
  by_cases h : r ∈ Ioc (s:ℝ) (t:ℝ) <;> simp [h,hx,hz]

lemma post_atom (W : Driver P F R) (i : Fin R.width) (x : Coef P F s) (h : s ≤ t)
    (ha : MeasurableSet[F q] A) :
    ∃ y w, Simple W (Pi.single i y) w ∧ Post q A (x.box t) y ∧
      ∀ᵐ ω ∂P, ω ∉ A → w ω = 0 := by
  classical
  by_cases hq : q ≤ t
  · have hm := F.mono (le_max_right s q) _ ha
    have hm' := F.le _ _ hm
    let z : Coef P F (max s q) := ⟨A.indicator x.x,
      (x.me.mono (F.mono (le_max_left s q)) le_rfl).indicator hm,
      x.mem.indicator hm'.nullMeasurableSet⟩
    have ht := max_le h hq
    refine ⟨z.box t,out W i z ht,Simple.atom i z ht,?_,?_⟩
    · filter_upwards [box_read x t,box_read z t] with r hr kr
      filter_upwards [hr,kr] with ω hx hz
      rw [hz]
      simp only [indicator,mem_setOf_eq,mem_Ioc,NNReal.coe_max,max_lt_iff,hx,z]
      split_ifs <;> grind
    filter_upwards [term_ae R W i ht z.me z.mem] with ω hw hn
    unfold out
    rw [hw]
    simp [z,hn]
  refine ⟨0,0,by simpa using (Simple.zero (W:=W)),?_,?_⟩
  · filter_upwards [box_read x t,Lp.coeFn_zero (Random P) 2 volume] with r hr hz
    rw [hz]
    filter_upwards [hr,Lp.coeFn_zero H 2 P] with ω hw he
    have h' : (t:ℝ) < q := NNReal.coe_lt_coe.mpr (lt_of_not_ge hq)
    simp only [Pi.zero_apply,he,indicator,mem_setOf_eq,hw,mem_Ioc]
    split_ifs <;> grind
  exact (Lp.coeFn_zero H 2 P).mono fun _ he _ => he
