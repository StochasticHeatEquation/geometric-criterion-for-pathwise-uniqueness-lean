import L43.SourcedCut

/-! Translate a forced equation itself, with respect to the same physical PRM.
All fields are read on their natural space-time restrictions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


variable {G : (ℝ → ℝ) → Ω → ℝ} {A B : Ω → ℝ × ℝ → ℝ}

omit m in
theorem move_equation (l s : ℝ≥0) (ω : Ω) {v : ℝ≥0 → Ω → ℝ → ℝ}
    {O X Q Z : Space}
    (he : ∀ᵐ p ∂Clock.spaceTime (l+s), slice v ω p = A ω p + X p)
    (ho : ⇑O =ᵐ[Clock.spaceTime (l+s)] A ω)
    (hq : ⇑Q =ᵐ[Clock.spaceTime s] B ω)
    (hc : move l (O + X - past l (O + X)) = Q + Z) :
    ∀ᵐ p ∂Clock.spaceTime s, slice (rel l v) ω p = B ω p + Z p := by
  have hm : ∀ᵐ p ∂Clock.spaceTime (l+s), (l:ℝ) < p.1 →
      slice v ω p = (O + X - past l (O + X) : Space) p := by
    rw [spaceTime_eq] at he ho ⊢
    filter_upwards [he,ho,ae_restrict_of_ae (Lp.coeFn_add O X),
      ae_restrict_of_ae (Lp.coeFn_sub (O+X) (past l (O+X))),
      ae_restrict_of_ae (past_ae l (O+X))] with p h1 h2 h3 h4 h5 hl
    rw [h4,Pi.sub_apply,h5,indicator_of_notMem
      (show p ∉ Prod.fst ⁻¹' Iic (l:ℝ) from hl.not_ge),sub_zero,h3,Pi.add_apply,h2,h1]
  have hv : ∀ᵐ p ∂Clock.spaceTime s,
      (O + X - past l (O + X) : Space) (tr l p) = B ω p + Z p := by
    rw [spaceTime_eq] at hq ⊢
    filter_upwards [hq,ae_restrict_of_ae (Lp.coeFn_add Q Z),
      ae_restrict_of_ae (move_ae l (O + X - past l (O+X)))] with p h1 h2 h3
    rw [← h3,hc,h2,Pi.add_apply,h1]
  filter_upwards [transfer l s hm,strip_eq l s,hv] with p h1 h2 h3
  have e := (h1 h2.1).trans h3
  rw [slice,h2.2] at e
  simpa only [slice,rel,tr,Prod.snd_add,zero_add] using e

include hu hb hc in
theorem sourced_full (hx : Full D freeHeat (l+h) U c v A)
    (hy : FullFormulas D l U c v (Y l) (heatTest l) G)
    (det : ∀ s ≤ h, ∃ O R Q : Ω → Space,
      (∀ᵐ ω ∂P, ⇑(O ω) =ᵐ[Clock.spaceTime (l+s)] A ω) ∧
      (∀ x : Space, ∀ᵐ ω ∂P, ⟪x-past l x,O ω⟫ =
        G (restartTest (l+s) l x) ω + ⟪x,R ω⟫) ∧
      (∀ᵐ ω ∂P, move l (measureOutput (l+s) l (Y l ω) + R ω) = Q ω) ∧
      (∀ᵐ ω ∂P, ⇑(Q ω) =ᵐ[Clock.spaceTime s] B ω)) :
    Full (Shift.prm D l) freeHeat h U (rel l c) (rel l v) B := by
  have hp : PredictableField (restart F l) (rel l v) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hx.1
  have hf := later_square hx.2.1
  have hd := later_multiplier l hc
  have hm : MeasurableSet (bandSet U (Ioi 0)) := measurable_snd (hu.prod measurableSet_Ioi)
  have h0 := after_cut_predictable l hx.1
  refine ⟨hp,hf,?_⟩
  intro s hs
  have hh : l+s ≤ l+h := add_le_add_right hs _
  have hv : Square P (l+s) univ v := hx.2.1.mono fun _ he => he.mono_measure (box_mono hh _)
  have hv' := after_cut_square l hv
  have hf' := later_square hv
  obtain ⟨X,hX,he⟩ := hx.2.2 _ hh
  obtain ⟨W,hW⟩ := jump_exists Conv.basis D (drive_pred freeHeat hc h0 (l+s)) hm
    (jump_clock hu hb a (drive_supp freeHeat hc _ _) (drive_mem hu freeHeat hc h0 hv' le_rfl))
  obtain ⟨Z,hZ⟩ := jump_exists Conv.basis (Shift.prm D l) (drive_pred freeHeat hd hp s) hm
    (jump_clock hu hb a (drive_supp freeHeat hd _ _) (drive_mem hu freeHeat hd hp hf' le_rfl))
  refine ⟨Z,hZ,?_⟩
  have hm' := jump_translate D hu hb hc hx.1 hv hf' hW hZ
  obtain ⟨O,R,Q,ho,hr,hv'',hq⟩ := det s hs
  have h1 := sourced_projection D hu hb hc le_self_add hx.1 hv hX hW hy hr
  filter_upwards [hm',h1,he,ho,hv'',hq] with ω hw hω h2 h3 h4 h5
  apply move_equation l s ω h2 h3 h5
  rw [hω,map_add,h4,hw]

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.sourced_full
