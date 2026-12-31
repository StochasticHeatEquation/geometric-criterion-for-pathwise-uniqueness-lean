import DS5GateMild09
import Unified.Local20.SignedWhiteMass14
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
open SHEUnified.Group11.Source (Prefix forced)
variable {W : WhiteNoise P G} {b : ℝ≥0 → Ω → ℝ → ℝ} {A : Paths.Process Ω}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)} {Z : Kernel Ω (ℝ≥0 × ℝ)}
    {J : ℝ≥0 → Ω → ℝ}

theorem mass_charge (V : FiniteMeasure (ℝ≥0 × ℝ)) (t : ℝ≥0) :
    (∫ q, block 0 t (fun _ => 1) q ∂V.toMeasure) = V.toMeasure.real (Prod.fst ⁻¹' Ioc 0 t) := by
  have e : block 0 t (fun _ => 1) =
      (Prod.fst ⁻¹' Ioc (0:ℝ≥0) t).indicator (fun _ : ℝ≥0 × ℝ => (1:ℝ)) := by
    funext q
    simp [block,indicator]
  rw [e,integral_indicator (measurable_fst measurableSet_Ioc),setIntegral_const]
  simp

theorem mass_read {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ ℝ}
    {p : Tail.Pred G b} {hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 b z ≠ ∞}
    (j : Tail.Walsh W e p hf J) :
    ∀ᵐ z ∂P, ∀ t, (white_window W p hf).noise t (fun _ => 1) z = J t z := by
  let h := white_window W p hf
  have hg : Good (fun _ => 1) := ⟨measurable_const,1,fun _ => by simp⟩
  obtain ⟨p₁,l₁,eq⟩ := j.scalarize (1:ℝ)
  have id : (fun s z y => inner ℝ (1:ℝ) (Tail.window 0 1 b s z y)) =
      testedCoeff (Tail.window 0 1 b) (fun _ => 1) := by
    funext s z y
    simp [testedCoeff]
  have aux : ∀ (H K : ℝ≥0 → Ω → ℝ → ℝ)
        (p : PredictableField G H) (q : PredictableField G K)
        (l : LocallySquareIntegrable P H) (k : LocallySquareIntegrable P K), H = K →
          localIntegral W p l = localIntegral W q k := by
    rintro _ _ _ _ _ _ rfl
    rfl
  filter_upwards [eq] with z hz t
  have et := hz t
  rw [Real.inner_apply,one_mul,aux _ _ p₁ (h.testPred hg) l₁ (h.testLocal hg) id] at et
  rw [WhiteInput.noise,dite_eq_left hg]
  exact et.symm

theorem mass_equation {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ ℝ}
    {p : Tail.Pred G b} {hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 b z ≠ ∞}
    (j : Tail.Walsh W e p hf J)
    (weak : WeakWhiteSigned (white_window W p hf) Y X S)
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (sp : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + A t z)
    (se : ∀ᵐ z ∂P, (S z).toMeasure = Z z) :
    ∀ t ≤ (1:ℝ≥0), ∀ᵐ z ∂P,
      ((A t z).mass : ℝ) = J t z + (Z z).real (Prod.fst ⁻¹' Ioc 0 t) := by
  intro t ht
  filter_upwards [white_mass (white_window W p hf) hy hx weak,mass_read j,sp,se]
    with z hw hj he hs
  have eq := hw t ht
  rw [hj,sourceTest,mass_charge,hs,he t ht] at eq
  refine Eq.trans ?_ eq
  simp [pair,measureReal_def,← FiniteMeasure.ennreal_mass, ENNReal.toReal_add]

theorem test_add {U V : State} {φ : ℝ → ℝ} (hφ : IsTest φ) :
    pair (U+V) φ = pair U φ + pair V φ := by
  rw [pair,pair,pair,FiniteMeasure.toMeasure_add]
  exact integral_add_measure (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)

theorem gap_prefix {p : Tail.Pred G b} {hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 b z ≠ ∞}
    (weak : WeakWhiteSigned (white_window W p hf) Y X S)
    (ha : ∀ᵐ ω ∂P, IsCadlag (fun t => A t ω))
    (sp : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + A t z)
    (se : ∀ᵐ z ∂P, (S z).toMeasure = Z z)
    (en : ∀ᵐ z ∂P, pathEnergy b 1 z ≠ ∞) :
    Prefix Z P A 1 ((SHEUnified.Group11.Source.WhiteData.through W p en).noise 1) := by
  intro t ht φ hφ
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hp : Good (fun q => φ q.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun q => hB _⟩
  let h := white_window W p hf
  have eq : (SHEUnified.Group11.Source.WhiteData.through W p en).noise 1 (block 0 t φ) =
      h.noise 1 (block 0 t φ) := by
    funext z
    simp only [SHEUnified.Group11.Source.WhiteData.noise,WhiteInput.noise,
      dite_eq_left (good_block 0 t hφ)]
    rfl
  filter_upwards [weak φ hφ,ha,sp,se,h.noise_block (s:=0) bot_le ht hφ] with z hw hc he hs hn
  have dr : (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift Y φ z s - Gaussian.drift X φ z s) =
      ∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift A φ z s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h₀
    rw [Gaussian.drift,Gaussian.drift,Gaussian.drift,he _ ((Real.toNNReal_le_iff_le_coe.mpr h₀.2).trans ht),
      test_add (second_test hφ),add_sub_cancel_left]
  refine ⟨SHEG14.SignedMild.drift_integrable hc hφ t,?_⟩
  have heq := hw t ht
  rw [he t ht,test_add hφ,add_sub_cancel_left,dr,sourceTest,hs] at heq
  rw [Pi.sub_apply,h.noise_initial hp,Pi.zero_apply,sub_zero] at hn
  rw [heq,forced,eq,hn,add_assoc]

#print axioms mass_charge
#print axioms mass_read
#print axioms mass_equation
#print axioms test_add
#print axioms gap_prefix
end DS5.Gate09
