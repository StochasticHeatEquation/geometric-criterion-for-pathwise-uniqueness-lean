import Group12.Common
import ZoomBridge.Chart

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology CompactlySupported NNReal ENNReal ContDiff
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Extension
variable {K : Law} {k b ρ L : ℝ} {H : FM → ℝ}

lemma holder_osc (h0 : H 0 = 0) {R : ℝ} (hR : spectralHolder H R (1/8)) :
    Osc (modulus Y cost (1/8)) (fun x : State => H x.val) R := by
  have e (x : Option State) : extZero (fun x : State => H x.val) x = H (state x) := by
    cases x <;> simp [extZero,state,h0]
  have y (x : Option State) : extZero Y x = Unified.Local17.Physical.moment (state x) 128 := by
    cases x <;> simp [extZero,state,Y,Unified.Local17.Physical.moment_zero]
  intro x z
  rw [e,e,modulus,y,y,← mul_assoc]
  exact hR (state x) (state z)

open Unified.Theory06

/-- A single extension value is used on every heat level containing μ.
Sequences of genuinely locally finite measures are included. -/
def Levels (G : Measure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, ∀ (s : ℕ → R5B.S L) (x : R5B.S L),
    Vague.realVague (fun n => (s n).val) x.val →
    Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val))

theorem chart_extension (common : Common K k b ρ H) (hb : b ∈ Ioc (0:ℝ) 1)
    (sm : Slice.ImageModulus K k b) (L : ℝ) :
    ∃ g, Vague.Extends Vague.embed H L g := by
  obtain ⟨_,mh,h0,dom,_,_,eig,⟨R,hr,osc⟩,_⟩ := common
  let f (x : State) := H x.val
  have mf : Measurable f := mh.comp measurable_subtypeVal
  have bd : CombinedBound V (modulus Y cost (1/8)) f (1+R) := by
    refine ⟨1,R,zero_le_one,hr,le_rfl,fun μ => ?_,holder_osc h0 osc⟩
    rw [one_mul,abs_of_nonneg (dom μ.val).1]
    exact (dom μ.val).2.trans_eq (weight_formula μ).symm
  have restored : restoreZero 0 f = H := by
    funext μ
    by_cases h : μ = 0
    · simp [h,h0]
    exact restoreZero_val f ⟨μ,h⟩
  have actEq (μ : FM) : act (full K k b) (restoreZero 0 f) μ = b^ρ * H μ := by
    rw [restored,full_read mh]
    exact eig b hb μ
  have bp := Real.rpow_pos_of_pos hb.1 ρ
  let F : ℕ → FM → ℝ := fun _ => H
  have mod : Vague.modulus (Vague.embed L) (Vague.restrict F L) := by
    intro ε he
    obtain ⟨η,pη,cmp⟩ := sm L (1+R) (b^ρ * (ε/2)) (mul_pos bp (half_pos he))
    refine ⟨η,pη,fun x y h n => ?_⟩
    have le := cmp x y h f mf bd
    rw [actEq,actEq,← mul_sub,abs_mul,abs_of_pos bp] at le
    rw [Real.dist_eq]
    exact (le_of_mul_le_mul_left le bp).trans_lt (half_lt_self he)
  obtain ⟨g,e,eq⟩ := Vague.extend_dense (Vague.embed_dense L) mod
  exact ⟨g 0,eq.continuous 0,e 0⟩

theorem global_extension (common : Common K k b ρ H) (hb : b ∈ Ioc (0:ℝ) 1)
    (sm : Slice.ImageModulus K k b) :
    ∃ G : Measure ℝ → ℝ, (∀ μ : FM, G μ.toMeasure = H μ) ∧ Levels G := by
  classical
  choose g hg using chart_extension common hb sm
  let G (μ : Measure ℝ) :=
    if h : Vague.code μ ∈ Vague.hull (Vague.valueY μ) then g _ ⟨_,h⟩ else 0
  have rep (L : ℝ) (x : R5B.S L) : G x.val = g L (R5B.chartEquiv L x) := by
    letI := x.property.1
    have s : Vague.code x.val ∈ Vague.hull (Vague.valueY x.val) :=
      Vague.mem_hull.mpr ⟨x.property.2.1,le_rfl⟩
    unfold G
    rw [dif_pos s]
    exact Vague.compatible x.property.2.2 (hg _) (hg L) ⟨_,s⟩
  have finite (μ : FM) : G μ.toMeasure = H μ := by
    let L := Vague.Y μ
    let a : Vague.Part L := ⟨μ,show Vague.Y μ ≤ L from le_rfl⟩
    exact (rep L (R5B.finite L a)).trans ((hg L).2 a)
  refine ⟨G,finite,?_⟩
  intro L v z cv
  have t := (R5B.chart_convergence L v z).mpr cv
  have out := ((hg L).1.tendsto _).comp t
  rw [← rep L z] at out
  exact out.congr' (.of_forall fun j => (rep L (v j)).symm)

end SHEUnified.Group12.Extension
end
#check @SHEUnified.Group12.Extension.holder_osc
#print axioms SHEUnified.Group12.Extension.holder_osc
#print SHEUnified.Group12.Extension.Levels
#check @SHEUnified.Group12.Extension.chart_extension
#print axioms SHEUnified.Group12.Extension.chart_extension
#check @SHEUnified.Group12.Extension.global_extension
#print axioms SHEUnified.Group12.Extension.global_extension
