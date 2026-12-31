import Unified.Theory14.Fine

open MeasureTheory ProbabilityTheory Set MeasurableSpace
noncomputable section
namespace Unified.Theory14

/-- Nested finite partitions. The code of an earlier stage is a deterministic
function of every later count vector. -/
structure Levels (Z : Type*) [mz : MeasurableSpace Z] where
  dim : ℕ → ℕ
  obs : (r : ℕ) → Z → Fin (dim r) → ℕ
  read : ∀ {r t}, r ≤ t → (Fin (dim t) → ℕ) → Fin (dim r) → ℕ
  agree : ∀ {r t} (h : r ≤ t) (z : Z), read h (obs t z) = obs r z
  gen : mz = ⨆ r, MeasurableSpace.comap (obs r) inferInstance

namespace Levels
variable {Z Ω : Type*} [mz : MeasurableSpace Z] [m : MeasurableSpace Ω] (L : Levels Z)

theorem obs_meas (r : ℕ) : Measurable (L.obs r) := by
  apply measurable_iff_comap_le.mpr
  exact (le_iSup (fun j => MeasurableSpace.comap (L.obs j) inferInstance) r).trans L.gen.ge

def cyl (r : ℕ) : Set (Set Z) :=
  {B | B = univ ∨ ∃ t, r ≤ t ∧ ∃ k, B = L.obs t ⁻¹' {k}}

theorem cyl_pi (r : ℕ) : IsPiSystem (L.cyl r) := by
  have aux {t u : ℕ} (htu : t ≤ u) {a : Fin (L.dim t) → ℕ} {b : Fin (L.dim u) → ℕ}
      (hn : ((L.obs t ⁻¹' {a}) ∩ (L.obs u ⁻¹' {b})).Nonempty) :
      (L.obs t ⁻¹' {a}) ∩ (L.obs u ⁻¹' {b}) = L.obs u ⁻¹' {b} := by
    obtain ⟨z, hz, hz'⟩ := hn
    change L.obs t z = a at hz
    change L.obs u z = b at hz'
    apply inter_eq_right.mpr
    intro w hw
    change L.obs u w = b at hw
    change L.obs t w = a
    rw [← L.agree htu w, hw, ← hz', L.agree, hz]
  intro A ha B hb hn
  rcases ha with rfl | ⟨t, ht, a, rfl⟩
  · simpa using hb
  rcases hb with rfl | ⟨u, hu, b, rfl⟩
  · rw [inter_univ]
    exact Or.inr ⟨t, ht, a, rfl⟩
  rcases le_total t u with h | h
  · exact Or.inr ⟨u, hu, b, aux h hn⟩
  · rw [inter_comm] at hn ⊢
    exact Or.inr ⟨t, ht, a, aux h hn⟩

theorem cyl_gen (r : ℕ) : mz = generateFrom (L.cyl r) := by
  apply le_antisymm
  · refine L.gen.le.trans (iSup_le fun j => ?_)
    let t := max r j
    have mt : Measurable[generateFrom (L.cyl r)] (L.obs t) := by
      intro B _
      rw [← biUnion_of_singleton B, preimage_iUnion]
      simp only [preimage_iUnion]
      exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        measurableSet_generateFrom (Or.inr ⟨t, le_max_left _ _, k, rfl⟩)
    have e : L.obs j = L.read (show j ≤ t from le_max_right _ _) ∘ L.obs t :=
      funext fun z => (L.agree _ z).symm
    rw [e]
    exact ((measurable_of_countable _).comp mt).comap_le
  · apply generateFrom_le
    intro B hb
    rcases hb with rfl | ⟨t, _, k, rfl⟩
    · exact MeasurableSet.univ
    · exact L.obs_meas _ (measurableSet_singleton k)

def fields {N : Ω → Z} (hN : Measurable N) : Filtration ℕ m where
  seq r := MeasurableSpace.comap (L.obs r ∘ N) inferInstance
  mono' := by
    intro r t h
    have e : L.obs r ∘ N = L.read h ∘ (L.obs t ∘ N) :=
      funext fun ω => (L.agree h (N ω)).symm
    dsimp only
    rw [e, ← comap_comp]
    exact comap_mono (measurable_of_countable _).comap_le
  le' r := ((L.obs_meas r).comp hN).comap_le

theorem input_meas {N : Ω → Z} (hN : Measurable N) :
    Measurable[⨆ r, L.fields hN r] N := by
  apply measurable_iff_comap_le.mpr
  refine (comap_mono L.gen.le).trans ?_
  rw [comap_iSup]
  simp only [comap_comp]
  exact le_rfl

#print axioms cyl_gen
#print axioms input_meas
end Levels
end Unified.Theory14
