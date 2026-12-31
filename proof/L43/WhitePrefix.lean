import L43.MixedSupport

/-! The same solution solves the Walsh equation at every deterministic
prefix, with the original white convolution and the old pre-insertion
field in the noise coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 430000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}
variable {A : Heat} {D : Set ℝ} {d : Ω → Plane → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem short_mem (hu : FieldL2 P F T u) (ht : t ≤ T) : FieldL2 P F t u :=
  ⟨hu.pred,hu.mem.mono fun _ hw => hw.mono_measure (shorter ht)⟩

theorem past_white (W : WhiteNoise P F) (hA : RestrictsHeat A)
    (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, past t (WalshLine.vector W T (drive A T b u) T ω) =
      Group16Stop.white W A t b u ω := by
  have hG := hu.drive_input A hb
  have hK := (short_mem hu ht).drive_input A hb
  have hid : WalshLine.vector W t (drive A t b u) t =ᵐ[P] Group16Stop.white W A t b u :=
    (WalshLine.spec W t).identify hK (Tail.walshMap_spec Conv.basis W hK.pred hK.clock_two)
  have coord' (x : Space) : ∀ᵐ ω ∂P,
      ⟪past t x,WalshLine.vector W T (drive A T b u) T ω⟫ =
      ⟪x,WalshLine.vector W t (drive A t b u) t ω⟫ := by
    let σ := fun _ : Ω => t
    have hs : IsStoppingTime F (liftTime σ) := isStoppingTime_const F t
    have he : timeWindow 0 T (coord (past t x) (drive A T b u)) =
        stopField (liftTime σ) (timeWindow 0 t (coord x (drive A t b u))) := by
      funext s ω y
      by_cases h : s ≤ t
      · simp only [timeWindow,stopField,liftTime,σ,mem_Ioc,WithTop.coe_le_coe,h,h.trans ht,
          and_true,coord,restrict_drive_inner hA ht]
        split_ifs <;> rfl
      simp only [timeWindow,stopField,liftTime,σ,mem_Ioc,WithTop.coe_le_coe,h,
        and_false,ite_false,coord,past_drive A x b u T t s ω y (lt_of_not_ge h)]
      split_ifs <;> rfl
    have h1 := hG.coord_mem (past t x)
    have h2 := hK.coord_mem x
    have hl := WalshLine.stop_local W (h2.pred.timeWindow 0 t) (WalshLine.local_window h2)
      (h1.pred.timeWindow 0 T) (WalshLine.local_window h1) hs (fun _ => ht) he
    filter_upwards [WalshLine.test W hG (past t x),WalshLine.test W hK x,hl] with ω e1 e2 e3
    rw [e1,e2,WalshLine.scalar_eq W h1,WalshLine.scalar_eq W h2]
    exact congrArg (Real.sqrt 2 * ·) e3
  filter_upwards [ae_all_iff.mpr fun i => coord' (Conv.basis i),hid] with ω h hi
  rw [← hi]
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,h i]

def actual_prefix (W : WhiteNoise P F) (T : ℝ≥0) (D : Set ℝ) (A : Heat)
    (b u : ScalarField Ω) (d : Ω → Plane → ℝ) : Prop :=
  FieldL2 P F T u ∧ ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂strip t D,
    slice u ω p = d ω p + Group16Stop.white W A t b u ω p

theorem physical_iff (W : WhiteNoise P F) (hA : RestrictsHeat A)
    (hb : Multiplier F D b L) :
    Driven (WalshLine.integral W T) D A b u d ↔ actual_prefix W T D A b u d := by
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu,?_⟩
    intro t ht
    have hl : strip t D ≤ strip T D := Measure.prod_mono (Measure.restrict_mono_set _
      (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht))) le_rfl
    filter_upwards [h,past_white W hA hb hu ht] with ω h1 h2
    filter_upwards [ae_mono hl h1,ae_mono (strip_le _ D) (prefix_representative h2)]
      with p hp he using hp.trans (congrArg (d ω p + ·) he)
  rintro ⟨hu,h⟩
  have hG := hu.drive_input A hb
  have hid : WalshLine.vector W T (drive A T b u) T =ᵐ[P] Group16Stop.white W A T b u :=
    (WalshLine.spec W T).identify hG (Tail.walshMap_spec Conv.basis W hG.pred hG.clock_two)
  refine ⟨hu,?_⟩
  filter_upwards [h T le_rfl,hid] with ω hw he
  change ∀ᵐ p ∂strip T D, slice u ω p =
    d ω p + WalshLine.vector W T (drive A T b u) T ω p
  rwa [he]

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.physical_iff
