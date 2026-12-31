import Group12Main.Thermal
import ZoomBridge.AllGate
import Group12Main.Concentrate
import Group12Main.Cut
import Unified.Theory09.OrderedPowerShortOrbit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}

def clipped (μ ν : FM) := min 1 (gap μ ν)

theorem clipped_nn (μ ν : FM) : 0 ≤ clipped μ ν :=
  le_min zero_le_one (tail_nonneg _ _)

theorem clipped_int {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {U W : Ω → FM} (mu : Measurable U) (mw : Measurable W) :
    Integrable (fun ω => clipped (U ω) (W ω)) p := by
  have mv : Measurable (fun ω => variation (U ω) (W ω)) := Local18.Focus.variationMeas mu mw
  have mg := (moment_meas (by norm_num : (0:ℝ) < 128)).comp mv
  refine (integrable_const (1:ℝ)).mono' (measurable_const.min mg).aestronglyMeasurable ?_
  filter_upwards with ω
  change ‖clipped (U ω) (W ω)‖ ≤ 1
  rw [Real.norm_of_nonneg (clipped_nn _ _)]
  exact min_le_left 1 (gap (U ω) (W ω))

theorem clip_bound {f : State → ℝ}
    (c : CombinedBound V (modulus Y cost (1/8)) f A) (μ ν : FM) :
    |restoreZero 0 f μ - restoreZero 0 f ν| ≤
      2*A * (loadPair μ ν ^ (1/2:ℝ) * clipped μ ν ^ (1/8:ℝ)) := by
  obtain ⟨N,S,hn,hs,sum,dom,osc⟩ := c
  have p := load_one μ ν
  have hx := tail_nonneg μ 128
  have hy := tail_nonneg ν 128
  have h := Real.rpow_nonneg (zero_le_one.trans p) (1/2:ℝ)
  rcases le_total (gap μ ν) 1 with small|large
  · rw [clipped,min_eq_right small]
    refine ((restore_osc osc μ ν).trans_eq (mul_assoc _ _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith : S ≤ 2*A)
      (mul_nonneg h (Real.rpow_nonneg (tail_nonneg _ _) _))
  rw [clipped,min_eq_left large,Real.one_rpow,mul_one]
  refine (abs_sub _ _).trans ((add_le_add (restore_size dom μ) (restore_size dom ν)).trans ?_)
  have a := wide_sqrt μ p (by unfold loadPair; linarith)
  have b' := wide_sqrt ν p (by unfold loadPair; linarith)
  have l := mul_le_mul_of_nonneg_right (by linarith : 2*N ≤ 2*A) h
  linarith [mul_le_mul_of_nonneg_left a hn,mul_le_mul_of_nonneg_left b' hn]

def matched (Q : Kernel FM FM) (μ ν : FM) (d : ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (p : Measure Ω) (U W : Ω → FM),
    IsProbabilityMeasure p ∧ Measurable U ∧ Measurable W ∧
    p.map U = Q μ ∧ p.map W = Q ν ∧
    (∫ ω, clipped (U ω) (W ω) ∂p) ≤ d

/-- Bounds all test functions with the same comparison, including runs
    with zero input or a terminal atom at zero. -/
theorem uniformly (a : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (hL : 0 < L) (he : 0 < ε) :
    let Q := full K (powerIndex α γ) b
    ∃ d : ℝ, 0 < d ∧ ∀ μ ν, Unified.Local17.Physical.moment μ 128 ≤ L → Unified.Local17.Physical.moment ν 128 ≤ L →
      matched Q μ ν d → ∀ f, Measurable f →
      CombinedBound V (modulus Y cost (1/8)) f A →
      |act Q (restoreZero 0 f) μ - act Q (restoreZero 0 f) ν| ≤ ε := by
  let k := powerIndex α γ
  let B := 1 + b^(-k)*Real.sqrt 128
  let H := 1 + L + L
  have bp := hb.1
  have nb : 0 ≤ B := by unfold B; positivity
  have ph : 0 < H := by unfold H; positivity
  obtain ⟨d,pd,pay⟩ := small_price he A B H
  refine ⟨d,pd,?_⟩
  rintro μ ν xm ym ⟨Ω,m,p,U,W,pr,mu,mw,u,w,small⟩ f mf c
  have law (x : FM) := ((actual_states a).1 x).heat b hb
  obtain ⟨ih,eh⟩ := height_mean hb (law μ) (law ν) mu mw u w
  have e : (∫ ω, loadPair (U ω) (W ω) ∂p) ≤ B * H :=
    eh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl xm) ym) nb)
  have ma := restore_meas mf
  have i (x : FM) : Integrable (restoreZero 0 f) (full K k b x) := by
    obtain ⟨N,S,_,_,_,dom,_⟩ := c
    exact ((wide_integrable hb.1 x (law x) k).const_mul N).mono'
      ma.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact restore_size dom y)
  have ix := i μ
  have iy := i ν
  rw [← u,integrable_map_measure ma.aestronglyMeasurable mu.aemeasurable] at ix
  rw [← w,integrable_map_measure ma.aestronglyMeasurable mw.aemeasurable] at iy
  let z := fun ω => |restoreZero 0 f (U ω) - restoreZero 0 f (W ω)|
  have av : |act (full K k b) (restoreZero 0 f) μ - act (full K k b) (restoreZero 0 f) ν| ≤
      ∫ ω, z ω ∂p := by
    rw [act,act,← u,← w,integral_map mu.aemeasurable ma.aestronglyMeasurable,
      integral_map mw.aemeasurable ma.aestronglyMeasurable]
    change |(∫ ω, (restoreZero 0 f ∘ U) ω ∂p) - ∫ ω, (restoreZero 0 f ∘ W) ω ∂p| ≤ _
    rw [← integral_sub ix iy]
    exact abs_integral_le_integral_abs
  have sd : (∫ ω, clipped (U ω) (W ω) ∂p) ≤ 1*d := by rwa [one_mul]
  exact av.trans ((mean_eighth (X := fun ω => loadPair (U ω) (W ω))
    (Y := fun ω => clipped (U ω) (W ω)) (A := z)
    ph pd (by positivity : 0 ≤ 2*A) ih (clipped_int mu mw) (ix.sub iy).abs
    (ae_of_all _ fun _ => zero_le_one.trans (load_one _ _))
    (ae_of_all _ fun _ => clipped_nn _ _) e sd
    (ae_of_all _ fun _ => clip_bound c _ _)).trans pay)

def Cut.trim (c : Cut R) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : FM :=
  ⟨c.crop μ,c.finite μ⟩

theorem Cut.level (c : Cut R) (x : R5B.S L) :
    letI := x.property.1
    Unified.Local17.Physical.moment (c.trim x.val) 128 ≤ L := by
  letI := x.property.1
  exact (integral_mono_measure (c.below x.val)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _) x.property.2.1).trans x.property.2.2

theorem short_order (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    Theory09.ShortOrder.{0} K (powerIndex α γ) b := by
  rcases a with ⟨hg,rfl,rfl,_⟩|⟨e,hg,rfl,rfl,_⟩
  · exact Theory09.ordered_power_short_order.{0} (i := none) hg hb
  · exact Theory09.ordered_power_short_order.{0} (i := some e) hg hb

/-- The input TV price after time b is Y_(1+127b), not Y_128.
    This removes arbitrary mass at infinity, uniformly on the level. -/
theorem discard (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hd : 0 < d) :
    let Q := full K (powerIndex α γ) b
    ∃ (R : ℝ) (c : Cut R), ∀ μ : FM, Unified.Local17.Physical.moment μ 128 ≤ L →
      μ ≠ c.trim μ.toMeasure → matched Q μ (c.trim μ.toMeasure) d := by
  let k := powerIndex α γ
  let S := b^(-k)
  let T := 1+127*b
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb'.2.le⟩
  have sp : 0 < S := Real.rpow_pos_of_pos hb.1 _
  have tp : 0 < T := by unfold T; linarith [hb.1]
  have tw : T < 128 := by unfold T; linarith [hb.2]
  let ζ := d / (S * L)
  have z : 0 < ζ := by unfold ζ; positivity
  obtain ⟨R,_,ext⟩ := ZoomBridge.narrow_outside tp tw z
  obtain ⟨c⟩ := make_cut R
  refine ⟨R,c,?_⟩
  intro μ hμ ne
  let ν := c.trim μ.toMeasure
  have le : ν.toMeasure ≤ μ.toMeasure := c.below _
  obtain ⟨Ω,m,p,U,W,pr,mu,mw,u,w,ord⟩ := short_order a hb' b ⟨le_rfl,bi.2⟩ μ ν le ne
  refine ⟨Ω,m,p,U,W,pr,mu,mw,u,w,?_⟩
  have law (x : FM) := ((actual_states a).1 x).heat b bi
  obtain ⟨ii,e,_⟩ := distance_mean bi (law μ) (law ν) mu mw u w le ord
  have eq : μ.toMeasure (Icc (-R) R) = ν.toMeasure (Icc (-R) R) := (c.mass μ.toMeasure).symm
  have small := ZoomBridge.ordered_exterior tp (by norm_num : (0:ℝ) < 128) le eq ext
  have vh : Unified.Local17.Physical.moment (variation μ ν) 128 ≤ L := by
    rw [ordered_variation le (by norm_num)]
    exact (sub_le_self _ (tail_nonneg _ _)).trans hμ
  refine (integral_mono (clipped_int mu mw) ii (fun ω => min_le_right 1 (gap (U ω) (W ω)))).trans
    (e.trans_le ((mul_le_mul_of_nonneg_left (small.trans (mul_le_mul_of_nonneg_left
      vh z.le)) sp.le).trans_eq ?_))
  change S * (ζ * L) = d
  unfold ζ
  field_simp

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.clip_bound
#print axioms SHEUnified.Group12.Slice.clip_bound
#check SHEUnified.Group12.Slice.matched
#print axioms SHEUnified.Group12.Slice.matched
#check SHEUnified.Group12.Slice.uniformly
#print axioms SHEUnified.Group12.Slice.uniformly
#check SHEUnified.Group12.Slice.Cut.level
#print axioms SHEUnified.Group12.Slice.Cut.level
#check SHEUnified.Group12.Slice.short_order
#print axioms SHEUnified.Group12.Slice.short_order
#check SHEUnified.Group12.Slice.discard
#print axioms SHEUnified.Group12.Slice.discard
