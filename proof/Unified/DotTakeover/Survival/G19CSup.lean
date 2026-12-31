import Unified.Clock
import Unified.DotTakeover.Survival.G19CRetime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → FM} {H : ℝ → Ω → ℝ} {r B t : ℝ} {U : Set Ω}

theorem averaged_mass_upper {μ : FM} {f : ℝ → ℝ} (hi : Integrable f μ.toMeasure)
    (up : ∀ y, f y ≤ 1) : (∫ y, f y ∂μ.toMeasure) ≤ (μ.mass:ℝ) := by
  refine (integral_mono hi (integrable_const (1:ℝ)) up).trans_eq ?_
  rw [integral_const,smul_eq_mul,mul_one]
  rfl

def elapsedSup (H : ℝ → Ω → ℝ) (r B : ℝ) :=
  {w | B ≤ sSup ((fun s => H s w) '' Icc 0 (r/2))}

theorem elapsed_eq (path : ∀ᵐ w ∂P, IsCadlag (fun s => X s w)) (hr : 0 < r)
    (mass : ∀ s ∈ Icc 0 (r/2), ∀ w, H s w ≤ ((X (t-r+s).toNNReal w).mass : ℝ))
    (cut : ∀ w, w ∈ U ↔ ∀ c : ℝ, c < B → ∃ s ∈ Icc 0 (r/2), c < H s w) :
    ∀ᵐ w ∂P, w ∈ elapsedSup H r B ↔ w ∈ U := by
  filter_upwards [path] with w hw
  obtain ⟨L,hL⟩ := Unified.Clock.below_some_level hw t.toNNReal
  have bd : BddAbove ((fun s => H s w) '' Icc 0 (r/2)) := by
    refine ⟨L,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (mass s hs w).trans (hL _ ⟨bot_le,Real.toNNReal_mono (by linarith [hs.2])⟩).le
  have ne : ((fun s => H s w) '' Icc 0 (r/2)).Nonempty :=
    (nonempty_Icc.mpr (by positivity)).image _
  rw [cut]
  change B ≤ sSup ((fun s => H s w) '' Icc 0 (r/2)) ↔ _
  constructor
  · intro high c hc
    obtain ⟨_,⟨s,hs,rfl⟩,p⟩ := (lt_csSup_iff bd ne).mp (hc.trans_le high)
    exact ⟨s,hs,p⟩
  intro hit
  by_contra! bad
  obtain ⟨s,hs,p⟩ := hit _ bad
  exact p.not_ge (le_csSup bd (mem_image_of_mem _ hs))

theorem elapsed_conditional {G : MeasurableSpace Ω} {M : Ω → ℝ}
    (eq : ∀ᵐ w ∂P, w ∈ elapsedSup H r B ↔ w ∈ U) (Z : Ω → ℝ)
    (h : P[Uᶜ.indicator Z | G] ≤ᵐ[P] M) :
    P[(elapsedSup H r B)ᶜ.indicator Z | G] ≤ᵐ[P] M := by
  have e : (elapsedSup H r B)ᶜ.indicator Z =ᵐ[P] Uᶜ.indicator Z := by
    filter_upwards [eq] with w hw
    by_cases hu : w ∈ U
    · rw [Set.indicator_of_notMem (show w ∉ (elapsedSup H r B)ᶜ from not_not.mpr (hw.mpr hu)),
        Set.indicator_of_notMem (show w ∉ Uᶜ from not_not.mpr hu)]
    rw [Set.indicator_of_mem (show w ∈ (elapsedSup H r B)ᶜ from mt hw.mp hu),
      Set.indicator_of_mem (show w ∈ Uᶜ from hu)]
  exact (condExp_congr_ae e).trans_le h

end SHEUnified.Group19
end

#check @SHEUnified.Group19.averaged_mass_upper
#print axioms SHEUnified.Group19.averaged_mass_upper
#check @SHEUnified.Group19.elapsedSup
#print axioms SHEUnified.Group19.elapsedSup
#check @SHEUnified.Group19.elapsed_eq
#print axioms SHEUnified.Group19.elapsed_eq
#check @SHEUnified.Group19.elapsed_conditional
#print axioms SHEUnified.Group19.elapsed_conditional
