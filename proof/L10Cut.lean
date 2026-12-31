import L10Solve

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

def cutOp (D : MarkedPRM δ P F) (k : ℕ) (he : 0 < ε) (hm : 0 < M) (S : ℝ≥0) :
    Integral P F S :=
  MarkScalarActual.integral D (measurable_snd ((active_meas k).prod
    (measurableSet_Ioc (a:=ε) (b:=M)))) measurableSet_Ioc (second_fin hm δ)
    (fun _ hp _ => ⟨he.trans hp.2.1,hp.2.2⟩) S

theorem cutSpec (D : MarkedPRM δ P F) (k : ℕ) (he : 0 < ε) (hm : 0 < M) (S : ℝ≥0) :
    MarkScalar (cutOp D k he hm S) D (bandSet (active k) (Ioc ε M)) :=
  MarkScalarActual.spec D (measurable_snd ((active_meas k).prod measurableSet_Ioc))
    measurableSet_Ioc (second_fin hm δ) (fun _ hp _ => ⟨he.trans hp.2.1,hp.2.2⟩) S

theorem cutJump (D : MarkedPRM δ P F) (k : ℕ) (he : 0 < ε) (hm : 0 < M)
    (hg : Group16Stop.FieldL2 P F S g) :
    Tail.Jump Conv.basis D (input S g) 0 S (bandSet (active k) (Ioc ε M))
      ((cutOp D k he hm S).vector (input S g)) :=
  MarkScalarActual.vector_spec D (measurable_snd ((active_meas k).prod measurableSet_Ioc))
    measurableSet_Ioc (second_fin hm δ) (fun _ hp _ => ⟨he.trans hp.2.1,hp.2.2⟩)
    (hg.drive_input _ (scalar_mul F 1))

theorem cut_rate (D : MarkedPRM δ P F) (k : ℕ) (he : 0 < ε) (hm : 0 < M)
    (S : ℝ≥0) (d η : ℝ) :
    lipRate (cutOp D k he hm S) d η = lipRate (capOp D k hm S) d η := rfl

theorem cut_marks (he : 0 < ε) (hem : ε ≤ M) (S : ℝ≥0) (k : ℕ)
    (A : Ω → ℝ≥0 × ℝ → ℝ) :
    markPart S (active k) (Ioc ε M) A + markPart S (active k) (Ioc 0 ε) A =
      markPart S (active k) (Ioc 0 M) A := by
  funext z
  simp only [markPart,Pi.add_apply,indicator,mem_prod,mem_Ioc]
  split_ifs <;> grind

theorem cut_split (he : 0 < ε) (hem : ε ≤ M) {X Y : ℝ≥0 → Ω → Conv.Space}
    (hj : Tail.Jump Conv.basis D H 0 S (band k M) J)
    (hx : Tail.Jump Conv.basis D H 0 S (bandSet (active k) (Ioc ε M)) X)
    (hy : Tail.Jump Conv.basis D H 0 S (band k ε) Y) :
    ∀ᵐ ω ∂P, J S ω = X S ω + Y S ω := by
  have h (i : Conv.indices) : ∀ᵐ ω ∂P, ⟪Conv.basis i,J S ω⟫ =
      ⟪Conv.basis i,X S ω⟫ + ⟪Conv.basis i,Y S ω⟫ := by
    have ha := (read_jump D Conv.basis
        (show Ioc ε M ⊆ Ioi 0 from fun _ hp => he.trans hp.1) hx i).add
      (read_jump D Conv.basis (show Ioc 0 ε ⊆ Ioi 0 from fun _ hp => hp.1) hy i)
    rw [cut_marks he hem] at ha
    have hb := read_jump D Conv.basis (show Ioc 0 M ⊆ Ioi 0 from fun _ hp => hp.1) hj i
    filter_upwards [hb.unique ha] with ω hw
    exact hw S
  filter_upwards [ae_all_iff.mpr h] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right,hw]

theorem step_split (D : MarkedPRM δ P F) (he : 0 < ε) (hm : 0 < M) (hem : ε ≤ M)
    (hc : Multiplier F (active k) c K) (hf : Weighted P F S η f) (hη : 0 < η)
    (ν : FiniteMeasure ℝ) (d : ℝ) :
    EqualOn P S (step (capOp D k hm S) ν d c f)
      (step (cutOp D k he hm S) ν d c f + lin (capOp D k he S) 0 (c*f)) := by
  have hg := (prod_weight hc hf).field hη
  have hi := cut_split he hem (capJump D k hm hg) (cutJump D k he hm hg) (capJump D k he hg)
  filter_upwards [hi,step_read (ν:=ν) (d:=d) (capSpec D k hm S).adapt hη hc hf,
    step_read (ν:=ν) (d:=d) (cutSpec D k he hm S).adapt hη hc hf,
    (maps _ (capSpec D k he S).adapt freeRows (scalar_mul F 1) (scalar_mul F 0) hg).2]
    with ω hw h1 h2 h3
  have hv := (Lp.coeFn_add ((cutOp D k he hm S).vector (input S (c*f)) S ω)
    ((capOp D k he S).vector (input S (c*f)) S ω)).filter_mono (ae_mono (LinearInputs16.time_le S))
  refine EventuallyEq.trans h1 (EventuallyEq.trans ?_ (h2.add h3).symm)
  filter_upwards [hv] with z hz
  simp only [mildValue,Pi.add_apply,Group16Stop.value,hw,hz,Group16Stop.drift,
    slice,scalar,zero_mul,mul_zero,integral_zero,add_zero]
  simp only [input]
  abel

end SHEUnified.TriHeat.JumpBand
end
