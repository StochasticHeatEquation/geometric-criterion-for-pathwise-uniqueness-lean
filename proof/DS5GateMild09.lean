import DS5GateWeakLaw09
import DS5GateSigned09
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
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
variable {W : WhiteNoise P G} {b : ℝ≥0 → Ω → ℝ → ℝ}
  {H : ℝ≥0 → Ω → ℝ → Conv.Space} {M : ℝ≥0 → Ω → Conv.Space}

theorem heat_input (hb : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ z y, H s z y = Pair.heat 1 b s z y)
    (D : Mild.Source) :
    (fun s z y => inner ℝ (Conv.test D) (Tail.window 0 1 H s z y)) =
      testedCoeff (Tail.window 0 1 b) (D.potential 1) := by
  funext s z y
  by_cases hs : s ∈ Ioc (0:ℝ≥0) 1
  · simp only [Tail.window,ite_eq_left hs,hb s hs,Pair.heat,real_inner_smul_right,testedCoeff]
    rw [Conv.atom_pair D 1 s y hs.1,mul_comm]
  simp [Tail.window,hs,testedCoeff]

theorem signed_mild (l : Shift.RandomPaths P G 2 g X u)
    (r : Shift.RandomPaths P G 2 g Y v)
    (sc : ScalarData P G 1 none (forcing ξ γ v))
    (en : ∀ᵐ z ∂P, MemLp (Couple.Lip.slice (diff u v) z) 2 (Clock.spaceTime 1))
    {p : Tail.Pred G b} {hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 b z ≠ ∞}
    (weak : WeakWhiteSigned (white_window W p hf) Y X (actualS G ξ γ v))
    {pH : Tail.Pred G H} {hH : ∀ᵐ z ∂P, Tail.clock 2 0 1 H z ≠ ∞}
    (j : Tail.Walsh W Conv.basis pH hH M)
    (hb : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ z y, H s z y = Pair.heat 1 b s z y) :
    ∀ᵐ z ∂P, realD (diff u v) z =ᵐ[Clock.spaceTime 1] (M 1 z + rawHeat ξ γ v z : Conv.Space) := by
  let h := white_window W p hf
  let S := actualS G ξ γ v
  have op := h.signed_operator (measuredS r.predictable sc) r.cadlag l.cadlag weak
  have he : ∀ᵐ z ∂P, MemLp (realD (diff u v) z) 2 (slab 0 1) := by
    rw [slab_one]
    exact en
  have hi : ∀ᵐ z ∂P, Y 0 z = X 0 z :=
    (r.initial.and l.initial).mono fun _ hz => hz.1.trans hz.2.symm
  refine separate_one (k:=fun z => M 1 z + rawHeat ξ γ v z) he ?_
  intro D
  obtain ⟨hg,hd⟩ := op.spacetime r.cadlag l.cadlag hi D
  have hj := j.scalarize (Conv.test D)
  rw [heat_input hb] at hj
  obtain ⟨p₁,f₁,h₁⟩ := hj
  filter_upwards [integrate_density r.cadlag l.cadlag (signed_left l r) he D,hd,h₁,
    positiveS sc,actual_source sc] with z hz hz' hj' hs eq
  have hd' : (∫ s in Ioc (0:ℝ) 1, (pair (Y s.toNNReal z) (D.slice s) -
      pair (X s.toNNReal z) (D.slice s))) = h.noise 1 (D.potential 1) z +
        sourceTest S (D.potential 1) z := by
    simpa only [NNReal.coe_one] using hz'.2
  have es : rawHeat ξ γ v z = ∫ q, Conv.atom 1 q.1 q.2 ∂(S z).toMeasure := by
    rw [rawHeat,← eq]
    rfl
  rw [hz,hd',inner_add_right,hj' 1,es,heat_dual (S z) (hs.mono fun _ hh => hh.1) D]
  simp only [WhiteInput.noise,dite_eq_left hg,sourceTest]

theorem actual_raw (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (hg : Measurable[G 0] g) :
    RawWhite W (whole hp) γ (leftDensity (lowerPath W f g)) (leftDensity (upperPath W f g)) := by
  obtain ⟨l,r,p,hf,weak⟩ := actual_weak W hp hγ rep hg
  have sc := actual_scalar W hp hγ.1 hγ.2 rep hg
  have en : ∀ᵐ z ∂P, MemLp (Couple.Lip.slice (diff (leftDensity (lowerPath W f g))
      (leftDensity (upperPath W f g))) z) 2 (Clock.spaceTime 1) := by
    filter_upwards [readers_energy W hp hγ rep hg] with z hz
    simpa only [Nat.cast_one] using hz 1
  obtain ⟨a,b,j⟩ := raw_walsh W (whole hp) (admissible hγ).pos.le hγ.2.le
    l.predictable r.predictable en
  have eq := signed_mild (p:=p) (hf:=hf) l r sc en weak j (by
    intro s hs z y
    rw [rawDrive,ite_eq_left hs.1]
    rfl)
  refine raw_of_walsh W (whole hp) j ?_
  filter_upwards [eq] with z hz
  have he := (Lp.coeFn_add (Tail.walshMap Conv.basis W 1
    (rawDrive (whole hp) γ (leftDensity (lowerPath W f g)) (leftDensity (upperPath W f g))) 1 z)
    (rawHeat ξ γ (leftDensity (upperPath W f g)) z)).filter_mono (ae_mono (time_le 1))
  filter_upwards [hz,he] with x hx hx'
  exact hx.trans (hx'.trans (add_comm _ _))

#print axioms heat_input
#print axioms signed_mild
#print axioms actual_raw
end DS5.Gate09
