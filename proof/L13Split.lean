import L13Cross

/- Cutting deterministic intervals on arbitrary adapted partitions. -/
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


def firstPart (d : Sample R P F 0 t) (h : s ≤ t) : Sample R P F 0 s where
  N := d.N
  time j := min (d.time j) s
  mono _ _ h := min_le_min (d.mono h) le_rfl
  first := by simp [d.first]
  last := by rw [d.last,min_eq_right h]
  b j i := if d.time j ≤ s then d.b j i else 0
  adapted j i := by
    split
    next hj => rw [min_eq_left hj]; exact d.adapted j i
    exact measurable_const
  mem j i := by
    split
    · exact d.mem j i
    exact MemLp.zero

def suffix (d : Sample R P F 0 t) (h : s ≤ t) : Sample R P F s t where
  N := d.N
  time j := max (d.time j) s
  mono _ _ h := max_le_max (d.mono h) le_rfl
  first := by simp [d.first]
  last := by rw [d.last,max_eq_left h]
  b := d.b
  adapted j i := (d.adapted j i).mono (F.mono (le_max_left _ _)) le_rfl
  mem := d.mem

def part (B : Set ℝ) (hb : MeasurableSet B) (u : Time P) :=
  ((Lp.memLp u).indicator hb.nullMeasurableSet).toLp _

lemma part_ae {B : Set ℝ} (hb : MeasurableSet B) (u : Time P) :
    ⇑(part B hb u) =ᵐ[volume] B.indicator (⇑u) :=
  MemLp.coeFn_toLp _

lemma part_cont {B : Set ℝ} (hb : MeasurableSet B) : Continuous (part (P:=P) B hb) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (part B hb u) (part B hb v),Lp.coeFn_sub u v,
    part_ae hb u,part_ae hb v] with z he hz hu hv
  rw [he,hz,Pi.sub_apply,hu,hv]
  by_cases h : z ∈ B <;> simp [h]

lemma input_evaluate (d : Sample R P F a b) (i : Fin R.width) :
    ⇑(input d i) =ᵐ[volume] fun z => ∑ j ∈ Finset.range d.N,
      (Ioc (d.time j:ℝ) (d.time (j+1):ℝ)).indicator (fun _ => (d.mem j i).toLp _) z := by
  unfold input
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun j =>
    slab_ae (d.time j) (d.time (j+1)) ((d.mem j i).toLp _)] with z hz
  exact Finset.sum_congr rfl fun j _ => hz j

lemma firstPart_input (d : Sample R P F 0 t) (h : s ≤ t) (i : Fin R.width) :
    input (firstPart d h) i = part (Iic (s:ℝ)) measurableSet_Iic (input d i) := by
  apply Lp.ext
  filter_upwards [input_evaluate (firstPart d h) i,input_evaluate d i,
    part_ae (measurableSet_Iic (a:=(s:ℝ))) (input d i)] with z ha hb hc
  rw [ha,hc]
  by_cases hz : z ≤ (s:ℝ)
  · rw [indicator_of_mem (mem_Iic.mpr hz),hb]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : d.time j ≤ s
    · have he : ((firstPart d h).mem j i).toLp _ = (d.mem j i).toLp _ := by
        apply Lp.ext
        filter_upwards [((firstPart d h).mem j i).coeFn_toLp,(d.mem j i).coeFn_toLp] with ω h₁ h₂
        rw [h₁,h₂]
        simp only [firstPart,ite_eq_left hj]
      rw [he]
      simp only [firstPart,min_eq_left hj,NNReal.coe_min,indicator,mem_Ioc,le_min_iff,hz,and_true]
    have hh := (hz.trans_lt (NNReal.coe_lt_coe.mpr (lt_of_not_ge hj))).not_gt
    simp only [firstPart,NNReal.coe_min,indicator,mem_Ioc,min_lt_iff,hh,hz.not_gt,or_false,false_and,
      ite_false]
  rw [indicator_of_notMem (show z ∉ Iic (s:ℝ) from hz)]
  apply Finset.sum_eq_zero
  intro j _
  apply indicator_of_notMem
  intro hk
  exact hz (hk.2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _)))

lemma suffix_input (d : Sample R P F 0 t) (h : s ≤ t) (i : Fin R.width) :
    input (suffix d h) i = part (Ioi (s:ℝ)) measurableSet_Ioi (input d i) := by
  apply Lp.ext
  filter_upwards [input_evaluate (suffix d h) i,input_evaluate d i,
    part_ae (measurableSet_Ioi (a:=(s:ℝ))) (input d i)] with z ha hb hc
  rw [ha,hc]
  by_cases hz : (s:ℝ) < z
  · rw [indicator_of_mem (mem_Ioi.mpr hz),hb]
    apply Finset.sum_congr rfl
    intro j _
    simp only [suffix,NNReal.coe_max,indicator,mem_Ioc,max_lt_iff,le_max_iff,hz.not_ge,hz,
      and_true,or_false]
  rw [indicator_of_notMem (show z ∉ Ioi (s:ℝ) from hz)]
  apply Finset.sum_eq_zero
  intro j _
  apply indicator_of_notMem
  intro hk
  exact hz (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (le_max_right _ _)) hk.1)

lemma value_split (d : Sample R P F 0 t) (h : s ≤ t) :
    value d W = value (firstPart d h) W + value (suffix d h) W := by
  apply Lp.ext
  filter_upwards [read d W,read (firstPart d h) W,read (suffix d h) W,
    Lp.coeFn_add (value (firstPart d h) W) (value (suffix d h) W)] with ω he ha hb hc
  rw [he,hc,Pi.add_apply,ha,hb]
  simp only [firstPart,suffix,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hj : d.time j ≤ s
  · rw [min_eq_left hj,max_eq_right hj,ite_eq_left hj]
    rcases le_total (d.time (j+1)) s with hk|hk
    · simp [min_eq_left hk,max_eq_right hk,inc]
    rw [min_eq_right hk,max_eq_left hk,← add_smul]
    unfold inc
    congr 1
    abel
  have hm := le_of_not_ge hj
  have hk := hm.trans (step d j)
  simp [min_eq_right hm,max_eq_left hm,min_eq_right hk,max_eq_left hk,inc]

end AnyRank.Refinement
#print axioms AnyRank.Refinement.firstPart_input
#print axioms AnyRank.Refinement.suffix_input
#print axioms AnyRank.Refinement.value_split
