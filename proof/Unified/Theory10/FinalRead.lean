import Unified.Theory10.UniqueFull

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E) {φ : ℝ≥0 × ℝ → E} {C : ℝ}
    {I J : ℝ≥0 → Ω → E} {X Y Z : Ω → E}

include hu hb hm hc in
theorem cap_full_state (hx : Capped D A T U M c u G) (hy : Full D A T U c v G)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C)
    (hi : Jump b D (stateRead (backward c φ) u) 0 T (bandSet U (Ioc 0 M)) I)
    (hj : Jump b D (stateRead (backward c φ) v) 0 T (bandSet U (Ioi 0)) J)
    (ex : ∀ᵐ ω ∂P, X ω = Z ω + I T ω - vectorDrift a T U M (stateRead (backward c φ) u) ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + J T ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) := by
  let W := stateRead (backward c φ) v
  have hp := backward_pred hc hy.1 hφ
  have hf := backward_sq hc hy.1 hy.2.1 hφ hC
  have hs : ∀ s ω y, y ∉ U → W s ω y = 0 := by
    intro s ω y hy'
    simp [W,stateRead,backward,hc.supp _ _ _ hy']
  obtain ⟨K,hK⟩ := jump_exists b D hp
    (show MeasurableSet (bandSet U (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb a hs hf)
  have hl : box T U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
  have he := hilbert_terminal D hu hb hm b le_rfl (backward_pred hc hx.1 hφ) hp
    (backward_sq hc hx.1 hx.2.1 hφ hC) hf hi hK ex
    (Y := fun ω => Z ω + K T ω - vectorDrift a T U M W ω) (ae_of_all _ fun _ => rfl)
    (by
      filter_upwards [cap_full_agreement D hu hb hm A hc hx hy] with ω hw
      filter_upwards [(Measure.absolutelyContinuous_of_le hl).ae_le hw] with p h
      simp only [vecTest,stateRead,h])
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  have hh : X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y := by
    filter_upwards [he,hac.ae_le ey,hac.ae_le (vector_corrected D hu hb hm b hp hf hK hj),
      cap_absent D hu hb hm (le_refl T) le_rfl] with ω hx' hy' hv hn
    rw [hx',hy',hv T le_rfl hn,add_sub_assoc]
  exact ⟨hh,return_event D hu hb hm hh⟩

include hu hb hc in
theorem full_state_exists (hy : Full D A T U c v G)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C) (hz : Measurable[F T] Z) :
    ∃ J Y, Jump b D (stateRead (backward c φ) v) 0 T (bandSet U (Ioi 0)) J ∧
      Measurable[F T] Y ∧ ∀ ω, Y ω = Z ω + J T ω := by
  have hs : ∀ s ω y, y ∉ U → stateRead (backward c φ) v s ω y = 0 := by
    intro s ω y hy'
    simp [stateRead,backward,hc.supp _ _ _ hy']
  obtain ⟨J,hJ⟩ := jump_exists b D (backward_pred hc hy.1 hφ)
    (show MeasurableSet (bandSet U (Ioi 0)) from measurable_snd (hu.prod measurableSet_Ioi))
    (jump_clock hu hb a hs (backward_sq hc hy.1 hy.2.1 hφ hC))
  exact ⟨J,fun ω => Z ω + J T ω,hJ,hz.add (hJ.1 T),fun _ => rfl⟩

variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {K : ℕ → ℝ≥0 → Ω → E} {R₀ : ℕ → Ω → E}

include hu hb hc in
theorem state_limit (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G)
    (hy : Full D A T U c v G) (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C)
    (hi : ∀ i, Jump b D (stateRead (backward c φ) (H i)) 0 T (bandSet U (Ioc 0 (i + 1 : ℝ))) (K i))
    (hj : Jump b D (stateRead (backward c φ) v) 0 T (bandSet U (Ioi 0)) J)
    (ex : ∀ i, ∀ᵐ ω ∂P, R₀ i ω = Z ω + K i T ω -
      vectorDrift a T U (i + 1 : ℝ) (stateRead (backward c φ) (H i)) ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + J T ω) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, R₀ i ω = Y ω := by
  have he (i : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < capTime D hu hb i ω → R₀ i ω = Y ω :=
    (cap_full_state D hu hb (by positivity : 0 < (i:ℝ) + 1) A hc b
      (h i) hy hφ hC (hi i) hj (ex i) ey).2
  filter_upwards [cover_time D hu hb T,ae_all_iff.mpr he] with ω hw hh
  exact hw.mono fun i h' => hh i h'

include hu hb hc in
theorem patch_state (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C) (hz : Measurable[F T] Z)
    (hi : ∀ i, Jump b D (stateRead (backward c φ) (H i)) 0 T (bandSet U (Ioc 0 (i + 1 : ℝ))) (K i))
    (ex : ∀ i, ∀ᵐ ω ∂P, R₀ i ω = Z ω + K i T ω -
      vectorDrift a T U (i + 1 : ℝ) (stateRead (backward c φ) (H i)) ω) :
    ∃ J Y, Jump b D (stateRead (backward c φ) (patch (capTime D hu hb) H))
        0 T (bandSet U (Ioi 0)) J ∧ Measurable[F T] Y ∧ (∀ ω, Y ω = Z ω + J T ω) ∧
      (∀ᵐ ω ∂P, ∀ᶠ i in atTop, R₀ i ω = Y ω) ∧
      ∀ (w : ℝ≥0 → Ω → ℝ → ℝ) (J' : ℝ≥0 → Ω → E) (Y' : Ω → E),
        Full D A T U c w G →
        Jump b D (stateRead (backward c φ) w) 0 T (bandSet U (Ioi 0)) J' →
        (∀ᵐ ω ∂P, Y' ω = Z ω + J' T ω) → Y =ᵐ[P] Y' := by
  have hy := patch_full D hu hb A hc h
  obtain ⟨J,Y,hJ,hY,ey⟩ := full_state_exists D hu hb A hc b hy hφ hC hz
  have he := state_limit D hu hb A hc b h hy hφ hC hi hJ ex (ae_of_all P ey)
  refine ⟨J,Y,hJ,hY,ey,he,?_⟩
  intro w J' Y' hw hJ' ey'
  filter_upwards [he,state_limit D hu hb A hc b h hw hφ hC hi hJ' ex ey'] with ω h1 h2
  obtain ⟨i,h3,h4⟩ := (h1.and h2).exists
  exact h3.symm.trans h4

end Unified.Theory10
#print axioms Unified.Theory10.patch_state
