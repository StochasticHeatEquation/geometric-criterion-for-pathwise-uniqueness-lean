import L43.Full
import SHEUnified.R2.StableMatchedPair
import SHEUnified.R2.CausalFull
import SHEUnified.R2.StrictInserts
import SHEUnified.R2.InsertionAtoms

/-! Unconditional stable field result for arbitrary finite insertion
tables on either domain. It is stated for the unmodified multiplier,
all marks, and the original input. Uniqueness holds against a competitor
solving only the single-horizon equation on each requested prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)
variable [F.IsComplete P] [F.IsRightContinuous] {d : ScalarField Ω}
    (O : Option (ℝ × ℝ))

def OriginalField (D : MarkedPRM a P F) (O : Option (ℝ × ℝ)) (T : ℝ≥0)
    (c u : ScalarField Ω) (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  Full D (stableHeat O) T univ c u G ∧
  ∀ S ≤ T, ∀ w, HorizonFull D (stableHeat O) S univ c w G →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 S →
      u p.1 ω p.2.1 = w p.1 ω p.2.1

include hu hb in
theorem original_field (pc : PredictableField F c) (hd : Multiplier F U d L)
    (he : SameCoefficient P T univ c U d) (hx : Full D (stableHeat O) T U d u G) :
    OriginalField D O T c u G := by
  refine ⟨full_mark_transport D hu pc hd.pred (same_coefficient_symm he) hx,?_⟩
  intro S hS w hw
  have hw' := full_horizon_transport D hu hb (stable_heat_restricts O) pc hd
    (same_coefficient_prefix he hS) hw
  have hx' : Full D (stableHeat O) S U d u G :=
    ⟨hx.1,hx.2.1.mono fun _ h => h.mono_measure (box_mono hS _),
      fun r hr => hx.2.2 r (hr.trans hS)⟩
  have h := full_unique D hu hb (stableHeat O) hd hx' hw'
  exact ⟨h,predictable_equal_at_atoms D hx.1 hw.1 h⟩

include hu hb hc in
theorem inserted_marked (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ u, Full D (stableHeat O) T U c u (givenField (T := T) O ξ (.inserted .empty I)) := by
  have eq := original_sources_field O ξ (MildSource.inserted (P := P) (T := T) .empty I)
  change givenField (T := T) O ξ (.inserted .empty I) = _ at eq
  rw [eq]
  cases O with
  | none =>
    obtain ⟨H,h⟩ := free_insert_caps_without_moments D hu hb hc I hξ T
    exact ⟨_,(build_full D hu hb freeHeat hc h).2.1⟩
  | some O =>
    obtain ⟨H,h⟩ := killed_insert_caps_without_moments D hu hb hc I (openInterval O) hξ T
    exact ⟨_,(build_full D hu hb _ hc h).2.1⟩

include hu hb in
theorem inserted_original (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ) :
    ∃ u, OriginalField D O T c u (givenField (T := T) O ξ (.inserted .empty I)) ∧
      ∀ {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ), ∃ w,
        OriginalField D O T c w
          (givenField (T := T) O ξ (.inserted .empty (strictPastInserts I hτ))) ∧
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ τ ω →
          u p.1 ω p.2 = w p.1 ω p.2) ∧
        ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          (p.1 : WithTop ℝ≥0) ≤ τ ω → u p.1 ω p.2.1 = w p.1 ω p.2.1 := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨u,hx⟩ := inserted_marked D hu hb hd I O hξ T
  refine ⟨u,original_field D hu hb O pc hd he hx,?_⟩
  intro τ hτ
  obtain ⟨w,hw⟩ := inserted_marked D hu hb hd (strictPastInserts I hτ) O hξ T
  have h := causal_full D hu hb (stableHeat O) hd hτ hx hw
    (fun _ _ => ae_of_all _ fun ω => ae_of_all _ fun p => strict_past_input O ξ I hτ ω p)
  exact ⟨w,original_field D hu hb O pc hd he hw,h,stopped_equal_at_atoms D hx.1 hw.1 hτ h⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.inserted_original
