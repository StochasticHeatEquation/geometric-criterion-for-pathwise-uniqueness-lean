import Unified.Local16.AncestorTuple14
import Unified.Local16.StrongTimeArrayActual

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas)
open Group17.StableArray Stable Couple
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

section RawLaw
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {δ : Stable.Index}
  [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

/-- The actual normalized Gaussian record law, including all original
array coordinates, does not depend on the physical realization. -/
theorem white_raw_law (W : WhiteNoise P F) (V : WhiteNoise Q G) (hc : Core Q) :
    P.map (whiteRecord W) = Q.map (whiteRecord V) := by
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := white_fiber W V hc
  have h := ae_all_iff.mpr fun i : Sheet .all =>
    j.white_agree ((G23.JointLaw.cell i).rectangle (startQ i.val) (stopQ i.val))
  have he : whiteRecord W ∘ p =ᵐ[R] whiteRecord V ∘ q := by
    filter_upwards [h] with w hw
    exact funext fun i => congrArg (Real.sqrt 2 * ·) (hw i).symm
  calc
    P.map (whiteRecord W) = (R.map p).map (whiteRecord W) :=
      congrArg (fun M : Measure Ω => M.map (whiteRecord W)) j.left.map_eq.symm
    _ = R.map (whiteRecord W ∘ p) := Measure.map_map (white_meas W) j.left.measurable
    _ = R.map (whiteRecord V ∘ q) := Measure.map_congr he
    _ = (R.map q).map (whiteRecord V) := (Measure.map_map (white_meas V) j.right.measurable).symm
    _ = Q.map (whiteRecord V) :=
      congrArg (fun M : Measure Δ => M.map (whiteRecord V)) j.right.map_eq

/-- Actual marked counts and all compensated box values together.
The coupling is on the genuine PRMs and uses uniqueness of their
compensated integrals, not a new product law. -/
theorem marked_raw_law (D : MarkedPRM δ P F) (J : MarkedPRM δ Q G) (hc : Core Q) :
    P.map (fullArray D .all) = Q.map (fullArray J .all) := by
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := jump_fiber D J hc
  have hb (s t : ℝ≥0) (a b : ℝ) :
      ∀ᵐ w ∂R, boxValue D s t a b (p w) = boxValue J s t a b (q w) := by
    have u := compensated_lift (E:=j.commonJump) j.left (j.left_past F G)
      (fun _ => .refl _ _) (exists_box D s t a b).choose_spec
    have v := compensated_lift (E:=j.commonJump) j.right (j.right_past F G)
      j.jump_agree (exists_box J s t a b).choose_spec
    exact (u.unique v).mono fun _ h => h t
  have h1 := ae_all_iff.mpr (fun i : Sheet .all =>
    hb (startQ i.val) (stopQ i.val) i.val.2.1 i.val.2.2)
  have h2 := ae_all_iff.mpr (fun i : Address .all => j.jump_agree (asWindow δ i))
  have he : fullArray D .all ∘ p =ᵐ[R] fullArray J .all ∘ q := by
    filter_upwards [h1,h2] with w h k
    exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i).symm)
  calc
    P.map (fullArray D .all) = (R.map p).map (fullArray D .all) :=
      congrArg (fun M : Measure Ω => M.map (fullArray D .all)) j.left.map_eq.symm
    _ = R.map (fullArray D .all ∘ p) :=
      Measure.map_map (fullArray_meas_filtered D .all) j.left.measurable
    _ = R.map (fullArray J .all ∘ q) := Measure.map_congr he
    _ = (R.map q).map (fullArray J .all) :=
      (Measure.map_map (fullArray_meas_filtered J .all) j.right.measurable).symm
    _ = Q.map (fullArray J .all) :=
      congrArg (fun M : Measure Δ => M.map (fullArray J .all)) j.right.map_eq
end RawLaw

section Kit
variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
/-- A stationary physical future shift, exact restart and simultaneous
independence for countable tuple reads. These fields are ALL constructed
in both branches below; they are not assumptions of the ancestors claim. -/
structure ShiftKit (ρ : Measure E) (f : Reader E) (r : ℝ≥0) where
  g : E → E
  preserving : MeasurePreserving g ρ ρ
  restart : ∀ μ : FM, ∀ᵐ z ∂ρ, tail r (f (μ,z)) = f ((f (μ,z)).val r,g z)
  tuple : ∀ {I : Type} [Countable I] [Nonempty I] (M : I → FM),
    IndepFun (fun z i => readState f (M i) r z) g ρ

theorem white_shift_kit {γ : ℝ} {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (hr : WhiteRestart.{0} ρ f) (r : ℝ≥0) :
    ∃ kit : ShiftKit ρ f r,
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        futureWhite W r =ᵐ[P] kit.g ∘ whiteRecord W := by
  obtain ⟨g,hg,he,hrest,hI⟩ := white_tuple_future h hf hr r
  obtain ⟨S,hc,W,X,u,x⟩ := white_source b h 0
  have hp := (white_original (b:=b) x hf).1
  let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop S.ℱ r)
  have hnoise : S.P.map (futureWhite W r) = ρ := by
    rw [← Measure.map_congr (white_record_shift W r),white_raw_law V W hc,hp.map_eq]
  have hpres : MeasurePreserving g ρ ρ := by
    refine ⟨hg,?_⟩
    calc
      ρ.map g = S.P.map (g ∘ whiteRecord W) := by rw [← hp.map_eq,Measure.map_map hg hp.measurable]
      _ = S.P.map (futureWhite W r) := Measure.map_congr (he W).symm
      _ = ρ := hnoise
  exact ⟨⟨g,hpres,hrest,hI⟩,he⟩

theorem marked_shift_kit {γ : ℝ} (δ : Stable.Index) {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ) {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (hr : MarkedRestart.{0} δ ρ f) (r : ℝ≥0) :
    ∃ kit : ShiftKit ρ f r,
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F),
        futureArray D r =ᵐ[P] kit.g ∘ fullArray D .all := by
  obtain ⟨g,hg,he,hrest,hI⟩ := marked_tuple_future δ h hf hr r
  obtain ⟨S,hc,D,X,u,x⟩ := marked_source δ b h 0
  have hp := (marked_original_map (b:=b) x hf).1
  let J := Shift.randomPRM D (τ:=fun _ => r) (at_stop S.ℱ r)
  have hnoise : S.P.map (futureArray D r) = ρ := by
    rw [← Measure.map_congr (marked_record_shift D r),marked_raw_law J D hc,hp.map_eq]
  have hpres : MeasurePreserving g ρ ρ := by
    refine ⟨hg,?_⟩
    calc
      ρ.map g = S.P.map (g ∘ fullArray D .all) := by rw [← hp.map_eq,Measure.map_map hg hp.measurable]
      _ = S.P.map (futureArray D r) := Measure.map_congr (he D).symm
      _ = ρ := hnoise
  exact ⟨⟨g,hpres,hrest,hI⟩,he⟩
end Kit

#print axioms white_raw_law
#print axioms marked_raw_law
#print axioms white_shift_kit
#print axioms marked_shift_kit
end Unified.Local16.Ancestor14
