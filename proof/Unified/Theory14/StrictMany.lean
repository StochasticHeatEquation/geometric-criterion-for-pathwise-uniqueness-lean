import Unified.Theory14.StrictZoom
import Mathlib.Data.Set.Card

/-! Terminal application at the geometric past times. The boundary
detectors and the uniform-in-centre estimates are separate inputs. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ENat
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {F : Filtration ℕ m}

theorem PastVersion.congr {B C : Set Ω} (h : PastVersion P F C) (e : B =ᵐ[P] C) :
    PastVersion P F B := by
  obtain ⟨S,hm,he⟩ := h
  refine ⟨S,hm,?_⟩
  filter_upwards [e,he] with ω hw hc
  exact hw.trans hc

/-- Index j stands for the strictly positive count m = j+1. -/
def many (Γ : Ω → Set ℝ) (j : ℕ) : Set Ω :=
  {ω | ((j+1 : ℕ) : ℕ∞) ≤ (Γ ω ∩ Ioo (-2) 2).encard}

omit m in
theorem infinite_iff {Γ : Ω → Set ℝ} {ω : Ω} :
    (Γ ω ∩ Ioo (-2) 2).Infinite ↔ ∀ j, ω ∈ many Γ j := by
  constructor
  · intro h j
    change ((j+1 : ℕ) : ℕ∞) ≤ (Γ ω ∩ Ioo (-2) 2).encard
    rw [h.encard_eq]
    exact le_top
  · intro h he
    obtain ⟨n,hn⟩ := he.exists_encard_eq_coe
    have ht : ((n+1 : ℕ) : ℕ∞) ≤ (Γ ω ∩ Ioo (-2) 2).encard := h n
    rw [hn] at ht
    exact (Nat.not_succ_le_self n) (by exact_mod_cast ht)

variable {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {b : ℝ}
    {Γ : Ω → Set ℝ} {A : ℕ → ℕ → Set Ω} {c : ℕ → ℝ} {H : Set Ω}

theorem boundary_versions (hb : 0 < b) (hu : b < 1) (had : Adapted G X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (he : ∀ᵐ ω ∂P, X 1 ω = Function.leftLim (fun s => X s ω) 1)
    (detect : ∀ j, ∃ U : Set (FiniteMeasure ℝ), MeasurableSet U ∧ many Γ j =ᵐ[P] X 1 ⁻¹' U)
    (j : ℕ) : PastVersion P (past G hb hu) (many Γ j) := by
  obtain ⟨_,hm,eq⟩ := detect j
  exact (state_event hb hu had hc he hm).congr eq

theorem infinite_version (hv : ∀ j, PastVersion P F (many Γ j)) :
    PastVersion P F {ω | (Γ ω ∩ Ioo (-2) 2).Infinite} := by
  unfold PastVersion at hv
  choose S hS he using hv
  refine ⟨⋂ j, S j, MeasurableSet.iInter hS,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω h
  exact infinite_iff.trans ((forall_congr' h).trans mem_iInter.symm)

theorem PastVersion.nullMeasurable {B : Set Ω} (h : PastVersion P F B) :
    NullMeasurableSet B P := by
  obtain ⟨C,hC,he⟩ := h
  have le : (⨆ i, F i) ≤ m := iSup_le F.le
  exact ⟨C,le _ hC,he⟩

variable [IsProbabilityMeasure P]

theorem infinite_on_hit (hb : 0 < b) (hu : b < 1) (had : Adapted G X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (he : ∀ᵐ ω ∂P, X 1 ω = Function.leftLim (fun s => X s ω) 1)
    (detect : ∀ j, ∃ U : Set (FiniteMeasure ℝ), MeasurableSet U ∧ many Γ j =ᵐ[P] X 1 ⁻¹' U)
    (ha : ∀ i k, MeasurableSet[G (whenPast b i)] (A i k)) (cp : ∀ j, 0 < c j)
    (lower : ∀ i k j, ∀ᵐ ω ∂P.restrict (A i k),
      c j ≤ P[flag (many Γ j) | G (whenPast b i)] ω)
    (visit : ∀ᵐ ω ∂P, ω ∈ H → ∃ᶠ i in atTop, ∃ k, ω ∈ A i k) :
    ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite := by
  have ht := conditional_hits (F := past G hb hu) (A := A) ha
    (boundary_versions hb hu had hc he detect) cp lower
  filter_upwards [ht,visit] with ω hw hv h
  exact infinite_iff.mpr (hw (hv h))

omit [IsProbabilityMeasure P] in
theorem positive_infinite (hp : 0 < P H)
    (h : ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite) :
    0 < P {ω | (Γ ω ∩ Ioo (-2) 2).Infinite} :=
  hp.trans_le (measure_mono_ae h)

end Unified.Theory14.StrictVisits
