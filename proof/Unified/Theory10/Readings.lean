import Unified.Theory10.ReadCap

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
variable {Z : Ω → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

def FullPair (S : ℝ≥0) (U : Set ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (Z : Ω → ℝ) (J : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  Compensated D (markPart S U (Ioi 0) (scalarRead (backward c f) u)) J ∧
    ∀ᵐ ω ∂P, Y ω = Z ω + J S ω

/-- Every quantified state is at one deterministic S. The full stochastic
integral is evaluated on the predictable patch of the original fields. -/
def Readings (A : Heat) (T S : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (G : Ω → ℝ × ℝ → ℝ) (Z : Ω → ℝ) : Prop :=
  ∃ (I : ℕ → ℝ≥0 → Ω → ℝ) (X : ℕ → Ω → ℝ) (J : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ),
    (∀ i, Measurable[F S] (X i) ∧ PairAt D U S (i+1 : ℝ) f c (H i) Z (I i) (X i)) ∧
    Measurable[F S] Y ∧ FullPair D S U f c (patch (capTime D hu hb) H) Z J Y ∧
    (∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < capTime D hu hb i ω → X i ω = Y ω) ∧
    (∀ᵐ ω ∂P, ∀ᶠ i in atTop, X i ω = Y ω) ∧
    (∀ (i : ℕ) K X', PairAt D U S (i+1 : ℝ) f c (H i) Z K X' → X i =ᵐ[P] X') ∧
    ∀ w J' Y', Full D A T U c w G → FullPair D S U f c w Z J' Y' → Y =ᵐ[P] Y'

include hu hb hc in
theorem readings (hS : S ≤ T) (h : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (hz : Measurable[F S] Z) :
    Readings D hu hb A T S f c H G Z := by
  choose I X hI hX hpair using fun i => build_pair D hu hb A hc hS (h i) hf hB hz
  have hs := fun i => restrict_cap D A (h i) hS
  obtain ⟨J,Y,hJ,hY,ey,hl,he⟩ := patch_state D hu hb A hc realBasis hs hf hB hz hI
    (R₀ := X) (fun i => (hpair i).2)
  refine ⟨I,X,J,Y,fun i => ⟨hX i,hpair i⟩,hY,
    ⟨real_jump D Subset.rfl hJ,ae_of_all _ ey⟩,?_,hl,?_,?_⟩
  · have eq (i : ℕ) : ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < capTime D hu hb i ω → X i ω = Y ω :=
      (cap_full_state D hu hb (by positivity : 0 < (i:ℝ)+1) A hc realBasis (hs i)
        (patch_full D hu hb A hc hs) hf hB (hI i) hJ (X := X i) (Z := Z)
        (hpair i).2 (ae_of_all _ ey)).2
    exact ae_all_iff.mpr eq
  · intro i K X' hk
    filter_upwards [(hpair i).1.unique hk.1,(hpair i).2,hk.2] with ω eq e1 e2
    rw [e1,e2,eq S]
  intro w J' Y' hw hy
  have hw' : Full D A S U c w G :=
    ⟨hw.1,hw.2.1.mono fun _ e => e.mono_measure (box_mono hS _),
      fun r hr => hw.2.2 r (hr.trans hS)⟩
  obtain ⟨K,_,hK,_⟩ := full_state_exists D hu hb A hc realBasis hw' hf hB hz
  refine he w K Y' hw' hK ?_
  filter_upwards [(real_jump D Subset.rfl hK).unique hy.1,hy.2] with ω eq e
  rw [e,eq S]

end Unified.Theory10
