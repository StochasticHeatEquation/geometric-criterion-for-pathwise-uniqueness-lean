import Group12Main.Compare
import Unified.Local17.CompactTests
import SHEUnified.R5B.WeightedVagueCompactness
import Mathlib.Geometry.Manifold.SmoothApprox

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open Unified.Theory06
open scoped CompactlySupported ContDiff BoundedContinuousFunction

def asTest (g : SmoothTest) : Vague.Test := ⟨⟨g.val,g.property.1.continuous⟩,g.property.2⟩
def observe (L : ℝ) (g : SmoothTest) (x : R5B.S L) := R5B.readTests L x (asTest g)

/-- A positive tolerance times p_128 is everywhere positive. Smooth
    approximation with this tolerance preserves compact support and
    controls all the locally finite measures in a level simultaneously. -/
lemma approximate (g : Vague.Test) (he : 0 < ε) (L : ℝ) :
    ∃ f : SmoothTest, ∀ x : R5B.S L,
      |observe L f x - R5B.readTests L x g| ≤ ε * L := by
  have hp : (0:ℝ)<128 := by norm_num
  obtain ⟨f,cf,near,supp⟩ := g.continuous.exists_contDiff_approx ⊤
    (continuous_const.mul (continuous_heatKernel hp) : Continuous (fun z => ε * heatKernel 128 z))
    (fun z => mul_pos he (heatKernel_pos hp z))
  let h : SmoothTest := ⟨f,cf,g.hasCompactSupport.mono supp⟩
  refine ⟨h,fun x => ?_⟩
  letI := x.property.1
  have i := (asTest h).integrable (μ := x.val)
  have j := g.integrable (μ := x.val)
  change |(∫ z, asTest h z ∂x.val) - ∫ z, g z ∂x.val| ≤ _
  rw [← integral_sub i j]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (i.sub j).abs (x.property.2.1.const_mul ε) (fun z => ?_)).trans ?_)
  · have nh : dist (f z) (g z) < ε * heatKernel 128 z := near z
    rw [Real.dist_eq] at nh
    exact nh.le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left x.property.2.2 he.le

theorem smooth_separates (hl : 0 < L) (x y : R5B.S L)
    (eq : ∀ g, observe L g x = observe L g y) : x = y := by
  apply (R5B.point_bijective L).1
  apply Subtype.ext
  funext t
  let g := t.val
  let a := R5B.readTests L x g
  let b := R5B.readTests L y g
  change a = b
  by_contra h
  have pos := abs_pos.mpr (sub_ne_zero.mpr h)
  let ε := |a-b| / (3*L)
  obtain ⟨f,bd⟩ := approximate g (by unfold ε; positivity : 0 < ε) L
  have r := abs_sub_le a (observe L f x) b
  rw [abs_sub_comm a (observe L f x),eq f] at r
  have l : |observe L f y - a| ≤ ε*L := by rw [← eq f]; exact bd x
  have m : |a-b| ≤ ε*L + ε*L := r.trans (add_le_add l (bd y))
  have e : ε * (3*L) = |a-b| := div_mul_cancel₀ _ (by positivity : 3*L ≠ 0)
  linarith

def sample (L : ℝ) (c : Cut R) (x : R5B.S L) : FM :=
  letI := x.property.1
  c.trim x.val

theorem sample_support (L : ℝ) (c : Cut R) (x : R5B.S L) :
    (sample L c x).toMeasure (tsupport c.g)ᶜ = 0 := by
  refine nonpos_iff_eq_zero.mp ((c.restricted x.val _).trans ?_)
  rw [Measure.restrict_apply (isClosed_tsupport _).measurableSet.compl,
    compl_inter_self,measure_empty]

theorem sample_weak (c : Cut R) {z : ℕ → R5B.S L} {x : R5B.S L}
    (h : Vague.realVague (fun n => (z n).val) x.val) :
    Tendsto (sample L c ∘ z) atTop (𝓝 (sample L c x)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  let g : Vague.Test := ⟨⟨fun x => c.g x * f x,c.g.continuous.mul f.continuous⟩,
    c.supp.mul_right⟩
  have e (y : R5B.S L) : (∫ t, f t ∂(sample L c y).toMeasure) =
      ∫ t, g t ∂y.val := c.read y.val f
  simp only [Function.comp_apply,e]
  exact h g

/-- One fixed compact support is allowed here. No tightness of the mass
of an arbitrary Y-bounded sequence is assumed. -/
def CompactImage (K : Law) (k b : ℝ) : Prop :=
  ∀ {x : ℕ → FM} {y : FM}, Tendsto x atTop (𝓝 y) →
    ∀ {S : Set ℝ}, IsCompact S → (∀ n, (x n).toMeasure Sᶜ = 0) → y.toMeasure Sᶜ = 0 →
      ∀ {A ε : ℝ} (f : ℕ → State → ℝ), (∀ i, Measurable (f i)) →
      (∀ i, CombinedBound V (modulus Y cost (1/8)) (f i) A) → 0 < ε →
        ∀ᶠ n in atTop, ∀ i,
          |act (full K k b) (restoreZero 0 (f i)) (x n) -
            act (full K k b) (restoreZero 0 (f i)) y| ≤ ε

theorem chart_sequence (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (compact : CompactImage K (powerIndex α γ) b)
    (f : ℕ → State → ℝ) (mf : ∀ n, Measurable (f n))
    (bd : ∀ n, CombinedBound V (modulus Y cost (1/8)) (f n) A)
    (hl : 0 < L) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ ν : Vague.Part L,
      dist (Vague.embed L μ) (Vague.embed L ν) < η → ∀ n,
      |act (full K (powerIndex α γ) b) (restoreZero 0 (f n)) μ.val -
       act (full K (powerIndex α γ) b) (restoreZero 0 (f n)) ν.val| ≤ ε := by
  let k := powerIndex α γ
  let Q := full K k b
  let F (μ : FM) (n : ℕ) := act Q (restoreZero 0 (f n)) μ
  letI := R5B.levelMetric L
  have vm := R5B.vague_level_metric_equiv L
  letI : CompactSpace (R5B.S L) := (R5B.vague_uniform_metric_transfer vm).1
  have ha : 0 ≤ A := by
    obtain ⟨N,S,hn,hs,le,_,_⟩ := bd 0
    exact (add_nonneg hn hs).trans le
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨d,pd,read⟩ := uniformly a bi ha hl (by linarith : 0 < ε/4)
  obtain ⟨R,c,discarded⟩ := discard a hb hl pd
  have crop (u : Vague.Part L) (n) :
      |F u.val n - F (sample L c (R5B.finite L u)) n| ≤ ε/4 := by
    by_cases e : u.val = c.trim u.val.toMeasure
    · have e' : F u.val n = F (sample L c (R5B.finite L u)) n :=
        congrArg (fun μ => F μ n) e
      rw [e',sub_self,abs_zero]
      linarith
    exact read _ _ u.property (c.level (R5B.finite L u))
      (discarded _ u.property e) (f n) (mf n) (bd n)
  have app (x : R5B.S L) :
      ∃ G : ℕ → ℝ, ∀ w : ℕ → Vague.Part L, Tendsto (R5B.finite L ∘ w) atTop (𝓝 x) →
        ∀ᶠ j in atTop, ∀ n, |F (w j).val n - G n| ≤ ε/2 := by
    refine ⟨F (sample L c x),?_⟩
    intro w hw
    let z := R5B.finite L ∘ w
    have close := compact
      (sample_weak c ((vm z x).mp hw)) c.supp
      (fun n => sample_support L c (z n)) (sample_support L c x) f mf bd
      (by linarith : 0 < ε/4)
    filter_upwards [close] with j hj
    intro n
    refine (abs_sub_le _ (F (sample L c (z j)) n) _).trans ?_
    exact (add_le_add (crop (w j) n) (hj n)).trans_eq (by ring)
  obtain ⟨η,pη,modu⟩ := common_limit (R5B.finite L) (fun w => F w.val) he app
  exact ⟨η,pη,fun μ ν h => modu μ ν h⟩

/-- One modulus for the entire combined-norm ball, including zero inputs.
The bounded family need not be countable or measurably parametrized. -/
def ImageModulus (K : Law) (k b : ℝ) : Prop :=
  ∀ L A ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ μ ν : Vague.Part L, dist (Vague.embed L μ) (Vague.embed L ν) < η →
    ∀ f : State → ℝ, Measurable f → CombinedBound V (modulus Y cost (1/8)) f A →
      |act (full K k b) (restoreZero 0 f) μ.val -
       act (full K k b) (restoreZero 0 f) ν.val| ≤ ε

theorem image_modulus (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (compact : CompactImage K (powerIndex α γ) b) :
    ImageModulus K (powerIndex α γ) b := by
  intro L A ε he
  by_cases hl : 0 < L
  case neg =>
    have z (u : Vague.Part L) : u.val = 0 := by
      by_contra nz
      exact hl ((Vague.y_pos nz).trans_le u.property)
    refine ⟨1,zero_lt_one,fun x y _ _ _ _ => ?_⟩
    rw [z x,z y,sub_self,abs_zero]
    exact he.le
  by_contra! bad
  obtain ⟨u,_,up,tu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x y near f mf bd fail using fun n => bad (u n) (up n)
  obtain ⟨η,pη,modu⟩ := chart_sequence a hb compact f mf bd hl he
  obtain ⟨n,hn⟩ := (tu.eventually (gt_mem_nhds pη)).exists
  exact (fail n).not_ge (modu (x n) (y n) ((near n).trans hn) n)

theorem tests_of_image (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (modu : ImageModulus K (powerIndex α γ) b) :
    testSmoothing (transition K (powerIndex α γ) b) (1/8) := by
  intro f A mf bd L hl ε he
  let k := powerIndex α γ
  letI := R5B.levelMetric L
  have vm := R5B.vague_level_metric_equiv L
  letI : CompactSpace (R5B.S L) := (R5B.vague_uniform_metric_transfer vm).1
  obtain ⟨η,pη,cmp⟩ := modu L A ε he
  have cont (g) : Continuous (observe L g) :=
    (continuous_apply (asTest g)).comp (R5B.vague_topology vm).continuous
  obtain ⟨m,g,r,pr,near⟩ := compact_tests (observe L) cont (smooth_separates hl) pη
  refine ⟨m,fun i => (g i).val,r,pr,fun i => (g i).property.1,fun i => (g i).property.2,?_⟩
  intro μ hm ν hn t n
  have h := cmp ⟨μ.val,hm⟩ ⟨ν.val,hn⟩ (near (R5B.finite L ⟨μ.val,hm⟩) (R5B.finite L ⟨ν.val,hn⟩) (fun i => t i)) (f n) (mf n) (bd n)
  have h₀ := ((actual_states a).1 0).heat b ⟨hb.1,hb.2.le⟩
  rw [full_restored hb.1 h₀ (mf n) k] at h
  change |restoreZero 0 (act (transition K k b) (f n)) μ.val -
    restoreZero 0 (act (transition K k b) (f n)) ν.val| ≤ ε at h
  rw [restoreZero_val,restoreZero_val] at h
  exact h

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.approximate
#print axioms SHEUnified.Group12.Slice.approximate
#check SHEUnified.Group12.Slice.smooth_separates
#print axioms SHEUnified.Group12.Slice.smooth_separates
#check SHEUnified.Group12.Slice.sample_support
#print axioms SHEUnified.Group12.Slice.sample_support
#check SHEUnified.Group12.Slice.sample_weak
#print axioms SHEUnified.Group12.Slice.sample_weak
#check @SHEUnified.Group12.Slice.chart_sequence
#print axioms SHEUnified.Group12.Slice.chart_sequence
#check @SHEUnified.Group12.Slice.image_modulus
#print axioms SHEUnified.Group12.Slice.image_modulus
#check @SHEUnified.Group12.Slice.tests_of_image
#print axioms SHEUnified.Group12.Slice.tests_of_image
