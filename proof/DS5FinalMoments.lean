import DS5LocalFinal
import DS5PhysicalMeans

/-! Strong maps realized on the very same input. Constants precede the
    probability space. Every accepted representative is covered. -/
noncomputable section
open Real
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Unified.Stable SheTheorem
open Unified.Local16 Strong
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.Group22.PathReader (leftDensity)
open Group17.StableArray (Data fullArray fullArray_meas_filtered)
open Unified.Couple (whiteCode)
open DS5.Box DS5.Mass DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Final
universe w
set_option maxHeartbeats 295000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {γ q L : ℝ}

theorem stable_moments (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) :
    StableMoments.{w} a L γ q := by
  have ad : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  have ha' := zero_lt_one.trans a.property.1
  have hγ := (div_pos zero_lt_one ha').trans_le hg
  have hq' : 1 < q := ((div_le_iff₀' ha').mp hg).trans_lt hj
  obtain ⟨l,B₀,hl₀,_,heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  let d := l/8
  let H := 8 * (Physical.upper a.val γ q L).toReal
  have hd : 0 < d := by unfold d; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  obtain ⟨ξ₀,h0,r⟩ := Uniform.global_stable.{w} a hg hg' hj hq hd hh
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [r] with ε he
  obtain ⟨he,c,C,hc,hC,k⟩ := he
  refine ⟨he,c,C,hc,hC,?_⟩
  intro ξ hp A ha hb hsub hl
  constructor
  · obtain ⟨Q,_,_,ρ,hρ,K',hK,f,hf,hr,_⟩ :=
      marked_shared_kernel.{w} a (marked_reg a ξ hp A ha hb) ad
    exact ⟨ρ,hρ,K',hK,f,hf,hr⟩
  intro ρ K' hK f hf Ω m P hP F hcomp hright D g mg hbox
  have path (x : FiniteMeasure ℝ) := marked_path D x _ ad hf
  have hadapt : ∀ x, Adapted F (evaluate f (fun _ => x) (fullArray D .all)) :=
    fun x => (path x).data.adapted
  have hu := predictable_random hf.measurable mg (fullArray_meas_filtered D .all) (stable_input D) hadapt
  have H₁ := Physical.from_frozen (d:=ClockRoot.Driver.marked D)
    (c:=active a ξ hp A ha hb) (γ:=γ) (V:=read f)
    (show Physical.HeatBox L l B₀ from heat) hq'.le hq
    (fullArray_meas_filtered D .all) (stable_input D) (read_meas hf.measurable) mg hbox
    (fun x _ => ⟨_,path x⟩)
  let u := rule (read f) g (fullArray D .all)
  exact ⟨hu,marked_meas D ε ξ γ hu,marked_finite D ε ξ γ u,
    bounds_congr (marked_mass D u he hp.le hγ.le hg'.le) (k D u ξ hp hl hu H₁),
    marked_formula D ε ξ γ hsub u⟩

theorem direct_white (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (V : Paths.Field Starting) (ξ : ℝ),
        ∀ hp : 0 < ξ, ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld V) →
        let u := fun t ω y => V t (g ω,whiteCode W ω) y
        let v := fun t ω y => V t (g ω,shiftedCode W ω) y
        Paths.PredictableField F.predictable u → (∀ x ∈ Local18.box L, ∃ Y,
          WhitePath W (everywhere ξ hp) γ x Y (rule V (fun _ => x) (whiteCode W))) →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  have hγ : 0 < γ := by linarith
  have hq' : 1 < q := by linarith
  obtain ⟨l,B₀,hl₀,_,heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  let d := l/8
  let H := 8 * (Physical.upper 2 γ q L).toReal
  have hd : 0 < d := by unfold d; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  obtain ⟨R,hr,hR⟩ := choose_tail hq' hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro Ω m P hp' F hcomp hright W g V ξ hp hl mg hb mV u v hu strong ho
  have mw : Measurable (whiteCode W) := code_meas.comp (val_meas W)
  have f := Physical.from_frozen (d:=ClockRoot.Driver.white W) (c:=everywhere ξ hp)
    (γ:=γ) (V:=V) (show Physical.HeatBox L l B₀ from heat) hq'.le hq
    mw (white_input W) mV mg hb (fun x hx => strong x hx)
  let U := coded V
  have hm : Measurable (fld U) := coded_meas mV
  have e : readOn U (changed W g) = v := by
    funext t ω y
    change V t (g ω,readCode (plus W ω)) y = _
    rw [shifted_code]
  dsimp only
  rw [← e] at ho ⊢
  obtain ⟨i,j,h⟩ := upper_white W mg hm hp.le hγ hg' hq' hu f
  have hlower := lower_white W mg hm hp.le hγ hg' hq' hd hr (hξ _ hp hl) hR hu f ho i
  have mv : Measurable (fld (readOn U (changed W g))) :=
    hm.comp (((changed_meas W mg).comp measurable_fst).prodMk measurable_snd)
  refine ⟨white_meas ξ γ mv,?_,bounds_congr (Filter.EventuallyEq.of_eq (white_mass hp.le hγ.le hg'.le mv))
    ⟨i,j,hlower.and h⟩⟩
  have ib := b_int hp.le hγ.le hg'.le hu f.first_int
  have ip := transfer_ae W mg (p:=fun x => Integrable (fun p => b ξ γ U (x,p)) area)
    (integrable_event ξ γ hm) ib.prod_right_ae
  filter_upwards [ip] with ω hi
  exact finite_white ξ γ ω hi

theorem gaussian_moments (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) :
    GaussianMoments.{w} L γ q := by
  have ad : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨ξ₀,c,C,h0,hc,hC,k⟩ := direct_white.{w} hL hg hg' hj hq
  refine ⟨ξ₀,c,C,h0,hc,hC,?_⟩
  intro ξ hp hl
  constructor
  · obtain ⟨Q,_,_,ρ,hρ,K',hK,f,hf,hr,_⟩ := white_shared_kernel.{w} (white_reg ξ hp) ad
    exact ⟨ρ,hρ,K',hK,f,hf,hr⟩
  intro ρ K' hK f hf Ω m P hP F hcomp hright W g mg hbox
  have path (x : FiniteMeasure ℝ) := white_path W x _ ad hf
  have hd : ∀ x, Adapted F (evaluate (recode f) (fun _ => x) (whiteCode W)) :=
    fun x => (path x).data.adapted
  have mw : Measurable (whiteCode W) := code_meas.comp (val_meas W)
  have hu := predictable_random (recode_meas hf.measurable) mg mw (white_input W) hd
  refine ⟨hu,?_⟩
  exact k W g (read (recode f)) ξ hp hl mg hbox (read_meas (recode_meas hf.measurable))
    hu (fun x _ => ⟨_,path x⟩)

/-- Both clauses of local-edited-source-moments-proof. -/
theorem local_edited_source_moments (hL : 0 < L) :
    (∀ (a : Index) (γ q : ℝ), 1/a.val ≤ γ → γ < 1 → a.val*γ < q → q < a.val →
      StableMoments.{w} a L γ q) ∧
    (∀ γ q : ℝ, 1/(2:ℝ) ≤ γ → γ < 1 → 2*γ < q → q < 2 →
      GaussianMoments.{w} L γ q) :=
  ⟨fun a _ _ => stable_moments a hL,fun _ _ => gaussian_moments hL⟩

#print axioms stable_moments
#print axioms gaussian_moments
#print axioms local_edited_source_moments
end DS5.Final
