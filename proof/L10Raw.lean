import TriHeatDrift

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

def block (S : ℝ≥0) (k : ℕ) (ε M : ℝ) := Ioc 0 S ×ˢ active k ×ˢ Ioc ε M

theorem block_meas (S : ℝ≥0) (k : ℕ) (ε M : ℝ) : MeasurableSet (block S k ε M) :=
  measurableSet_Ioc.prod ((active_meas k).prod measurableSet_Ioc)

def atomInput (H : Input Ω) (ω : Ω) (p : Stable.Point) : Conv.Space :=
  p.2.2 • H p.1 ω p.2.1

theorem one_band (he : 0 < ε) (M : ℝ) {A : Ω → ℝ≥0 × ℝ → ℝ}
    (ha : testSquare P S (active k) A) (δ : Stable.Index) :
    LocalOne δ P (markPart S (active k) (Ioc ε M) A) := by
  intro t
  filter_upwards [large_local (active_meas k) (active_bdd k) he ha δ t] with ω hw
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : p ∈ Ioc 0 S ×ˢ active k ×ˢ Ioc ε M
  · have h : p ∈ Ioc 0 S ×ˢ active k ×ˢ Ioi ε := ⟨hp.1,hp.2.1,hp.2.2.1⟩
    simp only [markPart,indicator_of_mem hp,indicator_of_mem h,le_refl]
  simp [markPart,hp]

theorem raw_integrable (D : MarkedPRM δ P F) (he : 0 < ε) (M : ℝ)
    (hh : Tail.Pred F H) (hs : Theory10.Square P S (active k) H) :
    ∀ᵐ ω ∂P, IntegrableOn (atomInput H ω) (block S k ε M) (D.N ω) := by
  let A := fun ω p => ‖vecTest H ω p‖
  have pa : testPred F A := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) := hh
    exact h.norm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have sa : testSquare P S (active k) A := hs.mono fun _ hx => hx.norm
  have hi := D.integrable_N (part_pred (active_meas k) measurableSet_Ioc pa)
    (one_band he M sa δ) S
  filter_upwards [hi] with ω hω
  have hm : Measurable (atomInput H ω) :=
    measurable_snd.snd.smul ((vec_meas hh).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst)))
  refine ((hω.mono_set (show block S k ε M ⊆ {p : Stable.Point | p.1 ≤ S}
    from fun _ hp => hp.1.2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (block_meas S k ε M)] with p hp
  rw [markPart,indicator_of_mem (show p ∈ Ioc 0 S ×ˢ active k ×ˢ Ioc ε M from hp),
    atomInput,norm_smul,Real.norm_of_nonneg (he.trans hp.2.2.1).le]
  exact le_rfl

theorem compensation (δ : Stable.Index) (he : 0 < ε) (hem : ε ≤ M)
    (ω : Ω) (hs : MemLp (vecTest H ω) 2 (box S (active k))) :
    IntegrableOn (atomInput H ω) (block S k ε M) (intensity δ) ∧
      (∫ p in block S k ε M, atomInput H ω p ∂intensity δ) =
        vectorDrift δ S (active k) ε H ω - vectorDrift δ S (active k) M H ω := by
  let B := upperBand δ S (active_meas k) (active_bdd k) he
  let C := upperBand δ S (active_meas k) (active_bdd k) (he.trans_le hem)
  have sub : C.carrier ⊆ B.carrier := fun _ h => ⟨h.1,h.2.1,hem.trans_lt h.2.2⟩
  have e : block S k ε M = B.carrier \ C.carrier := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun h => (not_lt.mpr hp.2.2.2) h.2.2⟩,
      fun hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2,le_of_not_gt fun h => hp.2 ⟨hp.1.1,hp.1.2.1,h⟩⟩⟩
  obtain ⟨hi,hb⟩ := tail_integral (active_meas k) (active_bdd k) he δ S _ hs
  have hc := (tail_integral (active_meas k) (active_bdd k) (he.trans_le hem) δ S _ hs).2
  rw [e]
  refine ⟨hi.mono_set sdiff_subset,?_⟩
  exact (setIntegral_sdiff C.measurable hi sub).trans (congrArg₂ (· - ·) hb hc)

theorem raw_graph (he : 0 < ε) (hem : ε ≤ M)
    (hh : Tail.Pred F H) (hs : Theory10.Square P S (active k) H)
    (hj : Tail.Jump Conv.basis D H 0 S (bandSet (active k) (Ioc ε M)) J) :
    ∀ᵐ ω ∂P, J S ω - vectorDrift δ S (active k) M H ω =
      (∫ p in block S k ε M, atomInput H ω p ∂D.N ω) -
        vectorDrift δ S (active k) ε H ω := by
  have hc (i : Conv.indices) := read_jump D Conv.basis
    (show Ioc ε M ⊆ Ioi 0 from fun _ hx => he.trans hx.1) hj i
  have hr (i : Conv.indices) := (hc i).isIntegral.unique
    ((D.canonical_iff _ _).mp (D.converges_one (hc i).predictable
      (one_band he M (coord_square Conv.basis hs i) δ)))
  filter_upwards [hs,raw_integrable D he M hh hs,ae_all_iff.mpr hr] with ω hsω hi hω
  obtain ⟨hi',hx⟩ := compensation (H:=H) δ he hem ω hsω
  suffices J S ω = (∫ p in block S k ε M, atomInput H ω p ∂D.N ω) -
      (∫ p in block S k ε M, atomInput H ω p ∂intensity δ) by
    rw [this,hx]
    abel
  apply Conv.basis.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply,inner_sub_right,← integral_inner hi,← integral_inner hi']
  have hv := hω i S
  let B := block S k ε M
  have e : {p : Stable.Point | p.1 ≤ S} ∩ B = B :=
    inter_eq_self_of_subset_right fun _ h => h.1.2
  let u := fun p : Stable.Point => p.2.2 * coordTest Conv.basis H i ω (p.1,p.2.1)
  change ⟪Conv.basis i,J S ω⟫ = (∫ p in {p : Stable.Point | p.1 ≤ S}, B.indicator u p ∂D.N ω) -
    (∫ p in {p : Stable.Point | p.1 ≤ S}, B.indicator u p ∂intensity δ) at hv
  have hm : MeasurableSet B := block_meas _ _ _ _
  rw [setIntegral_indicator hm,setIntegral_indicator hm,e] at hv
  simp only [atomInput,real_inner_smul_right]
  exact hv

end SHEUnified.TriHeat.JumpBand
end
