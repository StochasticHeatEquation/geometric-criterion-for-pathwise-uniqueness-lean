import DS5GateInc09
import DS5GatePrefix09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}


open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open SHEUnified.Group11 SHEUnified.Group19
open SHEUnified.Group11.Source (Moment.input Prefix)

def oneBasis : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis

theorem actual_response (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (hg : Measurable[G 0] g) :
    let X := lowerPath W f g
    let Y := upperPath W f g
    let u := leftDensity X
    let v := leftDensity Y
    let b := gap (whole hp) γ u v
    let A := inc X Y
    let edit := DS5.Mass.white ξ γ v
    ∃ (ms : Measurable edit) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space),
      let S := boxed edit ms
      ∃ e : Response P G 2 γ S A (gapDensity v u) b J M,
        Tail.Walsh W oneBasis e.coeff e.clock J ∧
        Tail.Walsh W Conv.basis (Pair.heat_pred e.coeff 1)
          (Pair.heat_fin (by norm_num : (0:ℝ)<2) e.clock) M ∧
        (∀ en : ∀ᵐ z ∂P, pathEnergy b 1 z ≠ ∞,
          Prefix S P A 1 ((SHEUnified.Group11.Source.WhiteData.through W e.coeff en).noise 1)) ∧
        (∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + A t z) := by
  intro X Y u v b A edit
  obtain ⟨l,r,p,hf,weak⟩ := actual_weak W hp hγ rep hg
  have sc := actual_scalar W hp hγ.1 hγ.2 rep hg
  obtain ⟨ho,ord⟩ := actual_order W hp hγ rep hg
  obtain ⟨ad,ct,zero,sp⟩ := inc_split l r ord
  have cad := ct.mono fun _ h => h.isCadlag
  have ms : Measurable edit := DS5.Mass.white_meas ξ γ (DS5.Box.field_meas r.predictable)
  let S := boxed edit ms
  have se : ∀ᵐ z ∂P, (actualS G ξ γ v z).toMeasure = S z := actual_source sc
  obtain ⟨J,j⟩ := Tail.walsh_exists oneBasis W p hf
  obtain ⟨M,k⟩ := Tail.walsh_exists Conv.basis W (Pair.heat_pred p 1)
    (Pair.heat_fin (by norm_num : (0:ℝ)<2) hf)
  have en : ∀ᵐ z ∂P, MemLp (Couple.Lip.slice (diff u v) z) 2 (Clock.spaceTime 1) := by
    filter_upwards [readers_energy W hp hγ rep hg] with z hz
    simpa only [Nat.cast_one] using hz 1
  have mild := signed_mild (p:=p) (hf:=hf) l r sc en weak k (fun _ _ _ _ => rfl)
  have e : Response P G 2 γ S A (gapDensity v u) b J M := by
    refine ⟨ad,cad,zero,gap_predictable r.predictable l.predictable,inc_left l r ord,?_,p,hf,
      mass_equation j weak l.cadlag r.cadlag sp se,?_⟩
    · filter_upwards [ho] with z hz
      rw [Clock.spaceTime,NNReal.coe_one] at hz
      filter_upwards [Measure.ae_ae_of_ae_prod hz] with s hs
      exact hs.mono fun y h => inc_amplitude hp (admissible hγ).pos.le hγ.2.le h
    · filter_upwards [mild,ho] with z hz h
      rw [Local17.Short.strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [Clock.spaceTime,NNReal.coe_one] at hz h
      filter_upwards [hz,h] with t ht hl
      rw [gapDensity,NNReal.coe_sub hl]
      exact ht
  exact ⟨ms,J,M,e,j,k,gap_prefix (p:=p) (hf:=hf) weak cad sp se,sp⟩

#print axioms actual_response
end DS5.Gate09
