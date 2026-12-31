import DS5RandomReader
import DS5ActualFamily
import DS5Uniform

/-! Strong maps realized on the very same input. Constants precede the
    probability space. Every accepted representative is covered. -/
noncomputable section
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
set_option maxHeartbeats 1450000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {γ q K L : ℝ}

def StableMoments (a : Index) (L γ q : ℝ) : Prop :=
  ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ : ℝ) (hp : 0 < ξ) (A : Set ℝ) (ha : OrdConnected A) (hb : Bornology.IsBounded A),
    spaceBox ⊆ A → ξ ≤ ξ₀ →
    (∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=a) (marked_reg a ξ hp A ha hb) γ) ρ K f ∧
      MarkedRestart.{w} a ρ f) ∧
    ∀ (ρ : Measure MarkedData) (K : Laws MarkedData) [IsMarkovKernel K] (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=a) (marked_reg a ξ hp A ha hb) γ) ρ K f →
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous],
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ),
        Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        let u := rule (read f) g (fullArray D .all)
        let S := marked D ε ξ γ u
        Paths.PredictableField F.predictable u ∧
        Measurable S ∧ (∀ ω, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) ∧
        (∀ᵐ ω ∂P, let p := First.site D (markBox a ε) ω;
          S ω = if p.2.2 ∈ DS5.Marks.band ε ∧ DS5.Marks.cdf a ε p.2.2 < 1/2 then
            ENNReal.ofReal (Edited.coeff A ξ γ p.2.1 (u p.1 ω p.2.1) *
              (DS5.Marks.raiseMark a ε p.2.2 - p.2.2)) • Measure.dirac (p.1,p.2.1)
          else 0)

def GaussianMoments (L γ q : ℝ) : Prop :=
  ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ (ξ : ℝ) (hp : 0 < ξ), ξ ≤ ξ₀ →
    (∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K f ∧ WhiteRestart.{w} ρ f) ∧
    ∀ (ρ : Measure WhiteData) (K : Laws WhiteData) [IsMarkovKernel K] (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K f →
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous],
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ),
        Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        let u := rule (read f) g (whiteRecord W)
        let v := rule (read f) g (encode ∘ shiftedCode W)
        Paths.PredictableField F.predictable u ∧
        ((∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B))

theorem stable_reader (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K)
    (clock : ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], MarkedClock a P F γ q K) :
    StableMoments.{w} a L γ q := by
  have ad : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  obtain ⟨ξ₀,h0,r⟩ := Uniform.stable_all.{w} a hL hg hg' hj hq hk clock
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
  have hd : ∀ x, Adapted F (evaluate f (fun _ => x) (fullArray D .all)) :=
    fun x => (path x).data.adapted
  have hu := predictable_random hf.measurable mg (fullArray_meas_filtered D .all) (stable_input D) hd
  refine ⟨hu,?_⟩
  exact k D g (read f) ξ hp A ha hb hsub hl mg hbox (read_meas hf.measurable) hu
    (fun x _ => ⟨_,path x⟩)

theorem gaussian_reader (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K)
    (clock : ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous], WhiteClock P F γ q K) :
    GaussianMoments.{w} L γ q := by
  have ad : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨ξ₀,c,C,h0,hc,hC,k⟩ := Uniform.gaussian_all.{w} hL hg hg' hj hq hk clock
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

#print axioms stable_reader
#print axioms gaussian_reader
end DS5.Final
