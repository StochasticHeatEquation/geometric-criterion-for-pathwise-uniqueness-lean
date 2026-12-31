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


structure Coef (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0) where
  x : Ω → H
  me : Measurable[F s] x
  mem : MemLp x 2 P

def Coef.later (x : Coef P F s) (h : s ≤ a) : Coef P F a :=
  ⟨x.x,x.me.mono (F.mono h) le_rfl,x.mem⟩

def Coef.box (x : Coef P F s) (t : ℝ≥0) := slab s t (x.mem.toLp _)
variable (W : Driver P F R)
def out (i : Fin R.width) (x : Coef P F s) (h : s ≤ t) := term R W i h x.x x.me x.mem

lemma split_out (x : Coef P F s) (h : s ≤ t) (ha : s ≤ a) (ht : a ≤ t) :
    out W i x h = out W i x ha + out W i (x.later ha) ht := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (out W i x ha) (out W i (x.later ha) ht),
    term_ae R W i h x.me x.mem,term_ae R W i ha x.me x.mem,
    term_ae R W i ht (x.later ha).me (x.later ha).mem] with ω he h₁ h₂ h₃
  rw [he,Pi.add_apply]
  unfold out
  rw [h₁,h₂,h₃]
  change _ = _ + _ • x.x ω
  rw [← add_smul]
  unfold inc
  rw [sub_add_sub_cancel']

lemma split_box (x : Coef P F s) (ha : s ≤ a) (ht : a ≤ t) :
    x.box t = x.box a + (x.later ha).box t := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (x.box a) ((x.later ha).box t),slab_ae s t (x.mem.toLp _),
    slab_ae s a (x.mem.toLp _),slab_ae a t (x.mem.toLp _)] with r he h₁ h₂ h₃
  rw [he,Pi.add_apply]
  change slab s t _ r = slab s a _ r + slab a t (x.mem.toLp _) r
  rw [h₁,h₂,h₃]
  have ha' : (s:ℝ) ≤ a := by exact_mod_cast ha
  have ht' : (a:ℝ) ≤ t := by exact_mod_cast ht
  simp only [indicator,mem_Ioc]
  split_ifs <;> first | rfl | simp | linarith
  all_goals grind

lemma early (x : Coef P F s) (y : Coef P F a) (h : s ≤ t) (k : a ≤ b) (gap : t ≤ a) :
    ⟪out W i x h,out W j y k⟫ = 0 := by
  have hm : Measurable[F a] (fun ω => inc R W i s t ω • x.x ω) := by
    have hi := (Propagation.right (R:=R) W h i).mono (F.mono gap) le_rfl
    have hx := x.me.mono (F.mono (h.trans gap)) le_rfl
    let : MeasurableSpace Ω := F a
    exact hi.smul hx
  exact past_inner R W j k hm (adapted_mem R W i h x.me x.mem) y.me y.mem

lemma boxes (x y : Coef P F s) (h : s ≤ t) :
    ⟪x.box t,y.box t⟫ = ⟪x.mem.toLp _,y.mem.toLp _⟫ * ((t:ℝ)-s) := by
  rw [L2.inner_def]
  have he : (fun r => ⟪x.box t r,y.box t r⟫) =ᵐ[volume]
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => ⟪x.mem.toLp _,y.mem.toLp _⟫) := by
    filter_upwards [slab_ae s t (x.mem.toLp _),slab_ae s t (y.mem.toLp _)] with r hx hy
    unfold Coef.box
    rw [hx,hy]
    by_cases h' : r ∈ Ioc (s:ℝ) (t:ℝ) <;> simp [h']
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),smul_eq_mul,mul_comm]
