import L43.Full

/-! Joint selection of actual finite-band solutions before and after each
insertion-mass cutoff. Matching holds at the budget hit, for all prefixes. -/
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
variable [F.IsComplete P] [F.IsRightContinuous]
    {Y : ℕ → ℕ → ScalarField Ω}

include hu hb hm hc in
theorem insert_hit_fields (hS : S ≤ T) (hε : ∀ j, 0 < ε j)
    (hx : ∀ j, Solves D A T U (ε j) M c (H j) (data I K ξ))
    (hy : ∀ k j : ℕ, Solves D A T U (ε j) M c (Y k j) (data (I.limit k) K ξ)) :
    Matched P F S I H Y := by
  refine ⟨fun k j => (hy k j).1,fun k j => (hy k j).2.1.mono
    fun _ hw => hw.mono_measure (box_mono hS _),?_⟩
  intro k j
  have h := stopped_locality D hu hb hm A hc (hε j).le (I.stop_hit k)
    (hy k j).1 (hx j).1 (hy k j).2.1 (hx j).2.1 (hy k j).2.2 (hx j).2.2
    (ae_of_all _ fun _ => ae_of_all _ fun p => I.input_eq _ _ p)
  exact h.mono fun _ hw => ae_mono (box_mono hS _) hw

def Table (D : MarkedPRM a P F) (A : Heat) (T : ℝ≥0) (U : Set ℝ) (M : ℝ)
    (c : ScalarField Ω) (I : Inserts F n) (K : ℝ × ℝ → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (ε : ℕ → ℝ) (v : ScalarField Ω)
    (H : ℕ → ScalarField Ω) (Y : ℕ → ℕ → ScalarField Ω) : Prop :=
  (∀ j, Solves D A T U (ε j) M c (H j) (data I K ξ)) ∧
  FieldLimit F P T H v ∧
  (∀ k j : ℕ, Solves D A T U (ε j) M c (Y k j) (data (I.limit k) K ξ)) ∧
  (∀ k : ℕ, ∃ w, AllBands D A T U M c w (data (I.limit k) K ξ) ∧ FieldLimit F P T (Y k) w) ∧
  ∀ S ≤ T, Matched P F S I H Y

include hu hb hm hc in
theorem table_of_bands (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M)
    (he : Tendsto ε atTop (𝓝 0)) (hx : AllBands D A T U M c v (data I K ξ))
    (hy : ∀ k : ℕ, ∃ w, AllBands D A T U M c w (data (I.limit k) K ξ)) :
    ∃ H Y, Table D A T U M c I K ξ ε v H Y := by
  choose H hH using fun j => hx.2.1 _ (hε j).le
  choose X hX using hy
  choose Y hY using fun k j => (hX k).2.1 _ (hε j).le
  exact ⟨H,Y,hH,hx.2.2 ε H hε hd he hH,hY,
    fun k => ⟨X k,hX k,(hX k).2.2 ε (Y k) hε hd he (hY k)⟩,
    fun _ hS => insert_hit_fields D hu hb hm A hc I K hS hε hH hY⟩

include hu hb hm hc in
theorem killed_insert_layer_limit (hξ : Measurable[F 0] ξ)
    (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M) (he : Tendsto ε atTop (𝓝 0))
    (hx : AllBands D (killed V) T U M c v (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener))) :
    ∃ H Y, Table D (killed V) T U M c I (V.density Wiener) ξ ε v H Y :=
  table_of_bands D hu hb hm (killed V) hc I _ hε hd he hx
    (fun k => killed_insert_unlocalize D hu hb hm hc (I.limit k) V hξ T)

include hu hb hm hc in
theorem free_insert_layer_limit (hξ : Measurable[F 0] ξ)
    (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M) (he : Tendsto ε atTop (𝓝 0))
    (hx : AllBands D freeHeat T U M c v (beforeInput I (startFlow ξ) impulseFlow)) :
    ∃ H Y, Table D freeHeat T U M c I freeK ξ ε v H Y :=
  table_of_bands D hu hb hm freeHeat hc I _ hε hd he hx
    (fun k => free_insert_unlocalize D hu hb hm hc (I.limit k) hξ T)

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.insert_hit_fields
#print axioms Unified.Theory11.BandClosure.killed_insert_layer_limit
#print axioms Unified.Theory11.BandClosure.free_insert_layer_limit
