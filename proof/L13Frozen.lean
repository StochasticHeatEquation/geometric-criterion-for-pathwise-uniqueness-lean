import L13Input

/- Subtract a refined integral from the frozen left-endpoint integral.
   Both terms use the same coordinates, including on repeated cells. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Refinement
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc beta)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   {R : Frame} {s t : ℝ≥0}

structure Frozen (R : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0) where
  b : Fin R.width → Ω → H
  adapted : ∀ i, Measurable[F s] (b i)
  mem : ∀ i, MemLp (b i) 2 P

lemma slab_join {a : ℝ≥0} (h₁ : s ≤ a) (h₂ : a ≤ t) (v : Random P) :
    slab s a v + slab a t v = slab s t v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (slab s a v) (slab a t v),
    slab_ae s a v,slab_ae a t v,slab_ae s t v] with y h e e' e''
  have ha : (s:ℝ) ≤ a := NNReal.coe_le_coe.mpr h₁
  have ht : (a:ℝ) ≤ t := NNReal.coe_le_coe.mpr h₂
  rw [h,Pi.add_apply,e,e',e'']
  by_cases h0 : y ≤ a
  · have hn : y ∉ Ioc (a:ℝ) (t:ℝ) := fun k => not_lt_of_ge h0 k.1
    rw [indicator_of_notMem hn,add_zero]
    simp only [indicator,mem_Ioc,h0,h0.trans ht,and_true]
  have hn : y ∉ Ioc (s:ℝ) (a:ℝ) := fun k => h0 k.2
  rw [indicator_of_notMem hn,zero_add]
  simp only [indicator,mem_Ioc,lt_of_not_ge h0,ha.trans_lt (lt_of_not_ge h0),true_and]

lemma slab_sub (s t : ℝ≥0) (v w : Random P) :
    slab s t (v-w) = slab s t v - slab s t w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (slab s t v) (slab s t w),
    slab_ae s t v,slab_ae s t w,slab_ae s t (v-w)] with y h e e' e''
  rw [h,Pi.sub_apply,e,e',e'']
  by_cases hy : y ∈ Ioc (s:ℝ) (t:ℝ) <;> simp [hy]

variable (d : Sample R P F s t) (x : Frozen R P F s)

lemma telescope (v : Random P) :
    ∑ j ∈ Finset.range d.N, slab (d.time j) (d.time (j+1)) v = slab s t v := by
  have aux (k) : ∑ j ∈ Finset.range k, slab (d.time j) (d.time (j+1)) v =
      slab s (d.time k) v := by
    induction k with
    | zero =>
      rw [d.first,Finset.sum_range_zero]
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero (Random P) 2 (volume : Measure ℝ),slab_ae s s v] with y hy h
      rw [hy,h]
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      exact slab_join (d.first.ge.trans (d.mono (Nat.zero_le k))) (step d k) v
  exact (aux d.N).trans (by rw [d.last])

def difference : Sample R P F s t where
  N := d.N
  time := d.time
  mono := d.mono
  first := d.first
  last := d.last
  b j i := x.b i - d.b j i
  adapted j i := by
    have ha := (x.adapted i).mono (F.mono (d.first.ge.trans (d.mono (Nat.zero_le j)))) le_rfl
    have hb := d.adapted j i
    let : MeasurableSpace Ω := F (d.time j)
    exact ha.sub hb
  mem j i := (x.mem i).sub (d.mem j i)

def fixed (t : ℝ≥0) (i : Fin R.width) := slab s t ((x.mem i).toLp _)

lemma input_difference (i : Fin R.width) :
    input (difference d x) i = fixed x t i - input d i := by
  unfold input fixed
  rw [← telescope d,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (congrArg (slab (d.time j) (d.time (j+1))) (MemLp.toLp_sub (x.mem i) (d.mem j i))).trans
    (slab_sub _ _ _ _)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : SheTheorem.WhiteNoise P F)

def one (h : s ≤ t) : Random P :=
  ∑ i, Coordinate.term R W i h (x.b i) (x.adapted i) (x.mem i)

lemma one_ae (h : s ≤ t) :
    ⇑(one x W h) =ᵐ[P] fun ω => ∑ i, inc R W i s t ω • x.b i ω := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i =>
    Coordinate.term_ae R W i h (x.adapted i) (x.mem i)] with ω hw
  exact Finset.sum_congr rfl fun i _ => hw i

theorem value_difference (h : s ≤ t) :
    value (difference d x) W = one x W h - value d W := by
  apply Lp.ext
  filter_upwards [read (difference d x) W,read d W,one_ae x W h,
    Lp.coeFn_sub (one x W h) (value d W)] with ω hl hr hx he
  rw [hl,he,Pi.sub_apply,hx,hr]
  change ∑ j ∈ Finset.range d.N, ∑ i, inc R W i (d.time j) (d.time (j+1)) ω •
    (x.b i ω - d.b j i ω) = _
  simp_rw [smul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul]
  have hu := Finset.sum_range_sub (fun j => beta R W i (d.time j) ω) d.N
  simp only [d.first,d.last] at hu
  exact congrArg (fun a : ℝ => a • x.b i ω) hu

end OrderChain.Refinement
#check OrderChain.Refinement.value_difference
#print axioms OrderChain.Refinement.input_difference
#print axioms OrderChain.Refinement.value_difference
