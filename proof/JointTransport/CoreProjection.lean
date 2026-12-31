import JointTransport.CoreWhite
import JointTransport.CoreMark

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Couple Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe v u
variable {Ω : Type u} {B : Type v} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c} {p : Ω → B}
    {α γ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u₀ : Paths.Field Ω}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

variable {x : B → Cad} {V : WhiteNoise R H} {J : MarkedPRM a R H}

/- Measurable events in the full, possibly uncountable, white-noise product
only require event-by-event equality up to null sets. -/
theorem white_law_of_versions {Y : Ω → Cad} (hY : Measurable Y)
    (hp : MeasurePreserving p P R) (hx : Measurable x) (he : x ∘ p =ᵐ[P] Y)
    (hv : ∀ A, (fun w => V.value A (p w)) =ᵐ[P] W.value A) :
    P.map (fun w => (Y w,whiteSignal W w)) = R.map (fun z => (x z,whiteSignal V z)) := by
  let f (w : Ω) := (Y w,whiteSignal W w)
  let g (w : Ω) := (x (p w),whiteSignal V (p w))
  have mf : Measurable f := hY.prodMk (white_meas W)
  have mt : Measurable (fun z => (x z,whiteSignal V z)) := hx.prodMk (white_meas V)
  have mg : Measurable g := mt.comp hp.measurable
  have agree : (inferInstance : MeasurableSpace (Cad × WhiteSignal)) ≤ eventsAgree P f g := by
    have hs : (inferInstance : MeasurableSpace WhiteSignal) ≤
        eventsAgree P (fun w => (f w).2) (fun w => (g w).2) := by
      refine iSup_le fun A => ?_
      rintro _ ⟨S,_,rfl⟩
      change ∀ᵐ w ∂P, W.value A w ∈ S ↔ V.value A (p w) ∈ S
      filter_upwards [hv A] with w hw
      rw [hw]
    refine sup_le ?_ ?_
    · rintro _ ⟨S,_,rfl⟩
      change ∀ᵐ w ∂P, Y w ∈ S ↔ (x ∘ p) w ∈ S
      filter_upwards [he] with w hw
      rw [hw]
    · rintro _ ⟨S,hS,rfl⟩
      exact hs S hS
  let k (z : B) := (x z,whiteSignal V z)
  change P.map f = R.map k
  rw [← hp.map_eq,Measure.map_map (show Measurable k from mt) hp.measurable]
  change P.map f = P.map g
  ext S hS
  rw [Measure.map_apply mf hS,Measure.map_apply mg hS]
  apply measure_congr
  have ha : ∀ᵐ w ∂P, f w ∈ S ↔ g w ∈ S := agree S hS
  filter_upwards [ha] with w hw using hw

theorem joint_map_of_versions {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {f : Ω → T} {g : B → T} {U : Ω → E} {Z : B → E}
    (hp : MeasurePreserving p P R) (hg : Measurable g) (hz : Measurable Z)
    (he : g ∘ p =ᵐ[P] f) (hn : Z ∘ p =ᵐ[P] U) :
    P.map (fun w => (f w,U w)) = R.map (fun z => (g z,Z z)) := by
  rw [← hp.map_eq,Measure.map_map (hg.prodMk hz) hp.measurable]
  apply Measure.map_congr
  filter_upwards [he,hn] with w h1 h2
  exact Prod.ext h1.symm h2.symm

theorem white_code_ae (hv : ∀ A, (fun w => V.value A (p w)) =ᵐ[P] W.value A) :
    whiteCode V ∘ p =ᵐ[P] whiteCode W := by
  filter_upwards [ae_all_iff.mpr fun i => hv (whiteRect i)] with w hw
  exact funext hw

theorem jump_code_ae (hj : ∀ A, (fun w => J.count A (p w)) =ᵐ[P] D.count A) :
    jumpCode J ∘ p =ᵐ[P] jumpCode D := by
  filter_upwards [ae_all_iff.mpr fun i => hj (jumpCell a i)] with w hw
  exact funext fun i => congrArg Nat.cast (hw i)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem mass_joint_of_versions {E : Type*} [MeasurableSpace E] {U : Ω → E} {Z : B → E}
    (hd : Paths.WeakData P F α μ X u₀) (hp : MeasurePreserving p P R)
    (ha : Adapted H (track x)) (hz : Measurable Z)
    (he : x ∘ p =ᵐ[P] path μ X) (hn : Z ∘ p =ᵐ[P] U) :
    P.map (fun w => (Real.arctan ((X 2 w).mass : ℝ),U w)) =
      R.map (fun z => (Real.arctan ((track x 2 z).mass : ℝ),Z z)) := by
  refine joint_map_of_versions hp (Real.continuous_arctan.measurable.comp
    (Clock.measurable_mass.comp ((ha 2).mono (H.le 2) le_rfl))) hz ?_ hn
  filter_upwards [he,path_agrees hd] with w hw hw'
  change x (p w) = path μ X w at hw
  simp only [Function.comp_def,track,hw,hw' 2]

theorem path_of_track [H.IsComplete R] [H.IsRightContinuous]
    {u : Paths.Field B} (hd : Paths.WeakData R H α μ (track x) u) :
    path μ (track x) =ᵐ[R] x := by
  filter_upwards [path_agrees hd] with z hz
  exact Subtype.ext (funext hz)

end Unified.JointTransport

#check @Unified.JointTransport.white_law_of_versions
#print axioms Unified.JointTransport.white_law_of_versions
#check @Unified.JointTransport.joint_map_of_versions
#print axioms Unified.JointTransport.joint_map_of_versions
#check @Unified.JointTransport.white_code_ae
#print axioms Unified.JointTransport.white_code_ae
#check @Unified.JointTransport.jump_code_ae
#print axioms Unified.JointTransport.jump_code_ae
#check @Unified.JointTransport.mass_joint_of_versions
#print axioms Unified.JointTransport.mass_joint_of_versions
#check @Unified.JointTransport.path_of_track
#print axioms Unified.JointTransport.path_of_track
