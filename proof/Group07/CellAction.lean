import Group07.Primitive
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- A predictable cell with bounded random multiplier. -/
structure BCell (F : Filtration ℝ≥0 m) (T : ℕ) where
  s : ℝ≥0
  S : Set Plane
  ms : MeasurableSet S
  fs : planeArea S ≠ ∞
  hs : ∀ p ∈ S, (s:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)
  β : Ω → H T
  known : Measurable[F s] β
  bd : ∃ L : ℝ, ∀ ω, ‖β ω‖ ≤ L

abbrev CellPair (P : Measure Ω) (T : ℕ) :=
  Lp (H T) 2 (P.prod (Clock.spaceTime T)) × Lp (H T) 2 P

namespace BCell
variable (c d : BCell F T)

def cut (A : Set Plane) (mA : MeasurableSet A) : BCell F T :=
  { c with
    S := c.S \ A
    ms := c.ms.diff mA
    fs := ne_top_of_le_ne_top c.fs (measure_mono sdiff_subset)
    hs := fun p hp => c.hs p hp.1 }

def part (A : Set Plane) (mA : MeasurableSet A) : BCell F T :=
  { c with
    S := c.S ∩ A
    ms := c.ms.inter mA
    fs := ne_top_of_le_ne_top c.fs (measure_mono inter_subset_left)
    hs := fun p hp => c.hs p hp.1 }

def merge : BCell F T where
  s := max c.s d.s
  S := c.S ∩ d.S
  ms := c.ms.inter d.ms
  fs := ne_top_of_le_ne_top c.fs (measure_mono inter_subset_left)
  hs := fun p hp => ⟨by
    rw [NNReal.coe_max]
    exact max_lt (c.hs p hp.1).1 (d.hs p hp.2).1, (c.hs p hp.1).2⟩
  β := fun ω => c.β ω + d.β ω
  known := (c.known.mono (F.mono (le_max_left _ _)) le_rfl).add
    (d.known.mono (F.mono (le_max_right _ _)) le_rfl)
  bd := by
    obtain ⟨b,hb⟩ := c.bd
    obtain ⟨e,he⟩ := d.bd
    exact ⟨b+e,fun ω => (norm_add_le _ _).trans (add_le_add (hb ω) (he ω))⟩

def scale (r : ℝ) : BCell F T :=
  { c with
    β := fun ω => r • c.β ω
    known := (measurable_const (a:=r)).smul c.known
    bd := by
      obtain ⟨b,hb⟩ := c.bd
      exact ⟨‖r‖*b, fun ω => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)⟩ }

variable [IsProbabilityMeasure P] (D : PlaneNoise P F k)

def input (p : Ω × Plane) : H T := c.S.indicator (fun _ => c.β p.1) p.2

def output (ω : Ω) : H T := (((D.count c.S ω:ℝ) - countRate k c.S) / k) • c.β ω

theorem meas : Measurable c.β := c.known.mono (F.le _) le_rfl

theorem beta_mem : MemLp c.β 2 P := by
  obtain ⟨L,hL⟩ := c.bd
  exact MemLp.of_bound c.meas.aestronglyMeasurable L (Eventually.of_forall hL)

theorem input_mem : MemLp c.input 2 (P.prod (Clock.spaceTime T)) := by
  have hm : MeasurableSet ((univ : Set Ω) ×ˢ c.S) := MeasurableSet.univ.prod c.ms
  have hf : P.prod (Clock.spaceTime T) (univ ×ˢ c.S) ≠ ∞ := by
    rw [Measure.prod_prod,area_on_strip c.ms c.hs]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) c.fs
  have eq : c.input = ((univ : Set Ω) ×ˢ c.S).indicator (fun p => c.β p.1) := by
    funext p
    by_cases hp : p.2 ∈ c.S <;> simp [input,indicator,hp]
  rw [eq,memLp_indicator_iff_restrict hm.nullMeasurableSet]
  have := Fact.mk hf.lt_top
  obtain ⟨L,hL⟩ := c.bd
  exact MemLp.of_bound (c.meas.comp measurable_fst).aestronglyMeasurable L
    (Eventually.of_forall fun p => hL p.1)

theorem output_mem : MemLp (c.output D) 2 P := by
  have hm := D.measurable c.S c.ms c.fs
  have hc : MemLp (fun ω => (D.count c.S ω:ℝ)) 2 P := by
    have ht := (poisson_moments (countRate k c.S)).1
    rw [← D.law c.S c.ms c.fs] at ht
    exact ht.comp_of_map hm.aemeasurable
  have hw := (hc.sub (memLp_const (countRate k c.S:ℝ))).mul_const (k:ℝ)⁻¹
  obtain ⟨L,hL⟩ := c.bd
  refine hw.of_le_mul (c:=L) ?_ (Eventually.of_forall fun ω => ?_)
  · have hz : Measurable (fun ω => ((D.count c.S ω:ℝ) - countRate k c.S) / k) :=
      (show Measurable (fun i : ℕ => ((i:ℝ) - countRate k c.S) / k) from .of_discrete).comp hm
    exact (hz.smul c.meas).aestronglyMeasurable
  · simp only [output,norm_smul,Pi.sub_apply,div_eq_mul_inv]
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (hL ω) (norm_nonneg _)

def act : CellPair P T := ((c.input_mem (P:=P)).toLp _,(c.output_mem D).toLp _)

theorem in_ae : ⇑(c.act D).1 =ᵐ[P.prod (Clock.spaceTime T)] c.input :=
  (c.input_mem (P:=P)).coeFn_toLp

theorem out_ae : ⇑(c.act D).2 =ᵐ[P] c.output D := (c.output_mem D).coeFn_toLp

omit [IsProbabilityMeasure P] in
theorem output_split (A : Set Plane) (mA : MeasurableSet A) :
    c.output D =ᵐ[P] (c.cut A mA).output D + (c.part A mA).output D := by
  let u := c.cut A mA
  let w := c.part A mA
  have e : c.S = u.S ∪ w.S := by
    change c.S = (c.S \ A) ∪ (c.S ∩ A)
    exact (sdiff_union_inter _ _).symm
  have hd : Disjoint u.S w.S := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  filter_upwards [D.version c.S c.ms c.fs,D.version u.S u.ms u.fs,
    D.version w.S w.ms w.fs] with ω hc hu hw
  rw [e,measure_union hd w.ms,hu,hw] at hc
  have he := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_add (by simp) (by simp)] at he
  simp only [ENNReal.toReal_natCast] at he
  have hr : (countRate k c.S:ℝ) = (countRate k u.S:ℝ) + countRate k w.S := by
    simp only [countRate,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,
      e,measure_union hd w.ms,ENNReal.toNNReal_add u.fs w.fs,NNReal.coe_add,mul_add]
  change (((D.count c.S ω:ℝ) - countRate k c.S) / k) • c.β ω =
    (((D.count u.S ω:ℝ) - countRate k u.S) / k) • c.β ω +
    (((D.count w.S ω:ℝ) - countRate k w.S) / k) • c.β ω
  rw [← add_smul,hr,e,← he,← add_div,add_sub_add_comm]

theorem act_split (A : Set Plane) (mA : MeasurableSet A) :
    c.act D = (c.cut A mA).act D + (c.part A mA).act D := by
  let u := c.cut A mA
  let w := c.part A mA
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [c.in_ae D,u.in_ae D,w.in_ae D,
      Lp.coeFn_add (u.act D).1 (w.act D).1] with p hc hu hw ha
    rw [Prod.fst_add,ha,Pi.add_apply,hc,hu,hw]
    by_cases h₁ : p.2 ∈ c.S <;> by_cases h : p.2 ∈ A <;>
      simp [input,u,w,cut,part,indicator,h,h₁]
  · exact (c.out_ae D).trans (((c.output_split D A mA).trans
      ((u.out_ae D).add (w.out_ae D)).symm).trans (Lp.coeFn_add _ _).symm)

theorem act_merge :
    (c.merge d).act D = (c.part d.S d.ms).act D + (d.part c.S c.ms).act D := by
  let u := c.part d.S d.ms
  let w := d.part c.S c.ms
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [(c.merge d).in_ae D,u.in_ae D,w.in_ae D,
      Lp.coeFn_add (u.act D).1 (w.act D).1] with p hc hu hw ha
    rw [Prod.fst_add,ha,Pi.add_apply,hc,hu,hw]
    by_cases h : p.2 ∈ c.S <;> by_cases h' : p.2 ∈ d.S <;>
      simp [input,u,w,part,merge,indicator,h,h']
  · filter_upwards [(c.merge d).out_ae D,u.out_ae D,w.out_ae D,
      Lp.coeFn_add (u.act D).2 (w.act D).2] with ω hc hu hw ha
    rw [Prod.snd_add,ha,Pi.add_apply,hc,hu,hw]
    simp only [output,u,w,part,merge,inter_comm d.S c.S,smul_add]

theorem act_scale (r : ℝ) : (c.scale r).act D = r • c.act D := by
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [(c.scale r).in_ae D,c.in_ae D,Lp.coeFn_smul r (c.act D).1] with p h g e
    rw [Prod.smul_fst,e,Pi.smul_apply,h,g]
    by_cases h : p.2 ∈ c.S <;> simp [input,scale,indicator,h]
  · filter_upwards [(c.scale r).out_ae D,c.out_ae D,Lp.coeFn_smul r (c.act D).2] with ω h g e
    rw [Prod.smul_snd,e,Pi.smul_apply,h,g]
    simp only [output,scale,smul_comm r]

end BCell

end SHEUnified.K2

#check SHEUnified.K2.BCell.input_mem
#print axioms SHEUnified.K2.BCell.input_mem
#check SHEUnified.K2.BCell.output_mem
#print axioms SHEUnified.K2.BCell.output_mem
#check SHEUnified.K2.BCell.output_split
#print axioms SHEUnified.K2.BCell.output_split
#check SHEUnified.K2.BCell.act_split
#print axioms SHEUnified.K2.BCell.act_split
#check SHEUnified.K2.BCell.act_merge
#print axioms SHEUnified.K2.BCell.act_merge
#check SHEUnified.K2.BCell.act_scale
#print axioms SHEUnified.K2.BCell.act_scale
