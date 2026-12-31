import L10Compare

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

variable {L : ℝ}

theorem initial_nonneg (S : ℝ≥0) (ν : FiniteMeasure ℝ) (hL : 0 ≤ L) :
    ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1,
      L * ⟪probe hL hz,Conv.init S ν⟫ ≤ Conv.init S ν z := by
  exact source_nonneg (Conv.atom S 0) (fun y => (0,y)) (fun _ => 1)
    (Conv.atom_integrable S 0 ν) (measurable_const.prodMk measurable_id)
    measurable_const (fun _ => zero_le_one)
    (ae_of_all _ fun _ => (one_smul ℝ _).symm) hL

theorem raw_nonneg (he : 0 < ε) {ω : Ω} [SigmaFinite (D.N ω)]
    (hp : PredictableField F g) (hn : ∀ t ω y, 0 ≤ g t ω y) (hL : 0 ≤ L)
    (hi : IntegrableOn (atomInput (input S g) ω) (block S k ε M) (D.N ω)) :
    let R := ∫ p in block S k ε M, atomInput (input S g) ω p ∂D.N ω
    ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1,
      L * ⟪probe hL hz,R⟫ ≤ R z := by
  let r := fun p : Stable.Point => (p.1,p.2.1)
  have hr : Measurable r := measurable_fst.prodMk measurable_snd.fst
  have hm : Measurable (vecTest g ω) :=
    (vec_meas (H:=g) hp).comp measurable_prodMk_left
  refine source_nonneg _ r (fun p => max p.2.2 0 * vecTest g ω (r p)) hi hr
    ((measurable_snd.snd.max measurable_const).mul (hm.comp hr))
    (fun p => mul_nonneg (le_max_right _ _) (hn _ _ _)) ?_ hL
  filter_upwards [ae_restrict_mem (block_meas S k ε M)] with p hp
  simp only [atomInput,input,drive,freeHeat,scalar,ite_eq_left hp.1.1,one_mul,
    max_eq_left (he.trans hp.2.2.1).le,r,vecTest,smul_smul]

theorem damped_box (L : ℝ) (g : ScalarField Ω) (ω : Ω)
    (hs : ∀ t ω y, y ∉ active k → g t ω y = 0)
    (z : Plane) (S : ℝ≥0) :
    (∫ q, decay L z (q.1,q.2) * massRow id (vecTest g ω) q z ∂box S (active k)) =
      ∫ q, dampKernel L z q * slice g ω q ∂Clock.spaceTime S := by
  let w : Plane → ℝ := fun q => dampKernel L z q * slice g ω q
  let B : Set (ℝ≥0 × ℝ) := Prod.snd ⁻¹' active k
  have hb : box S (active k) = (box S univ).restrict B := by
    unfold box
    rw [Measure.restrict_restrict (measurable_snd (active_meas k))]
    congr 1
    ext q
    exact ⟨fun hx => ⟨hx.2,hx.1,trivial⟩,fun hx => ⟨hx.2.1,hx.1⟩⟩
  change _ = ∫ q, w q ∂Clock.spaceTime S
  rw [hb,← Local20.Cap.box_integral S w,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
      simp [massRow,vecTest,hs _ ω _ (show q.2 ∉ active k from hq)])]
  apply integral_congr_ae
  filter_upwards with q
  simp [massRow,vecTest,Local20.Cap.embed,w,dampKernel,kernel,decay,slice,mul_assoc]

theorem drift_decay (hL : 0 ≤ L) (hp : PredictableField F g)
    (hn : ∀ t ω y, 0 ≤ g t ω y) (hs : ∀ t ω y, y ∉ active k → g t ω y = 0)
    {ω : Ω} (hi : MemLp (vecTest (input S g) ω) 2 (box S (active k))) :
    let Y := ∫ p, vecTest (input S g) ω p ∂box S (active k)
    ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1,
      Y z - L * ⟪probe hL hz,Y⟫ =
        ∫ p, dampKernel L z p * slice g ω p ∂Clock.spaceTime S := by
  let : IsFiniteMeasure (box S (active k)) := finite_box (active_bdd k) S
  have hm : Measurable (vecTest g ω) :=
    (vec_meas (H:=g) hp).comp measurable_prodMk_left
  have he : ∀ᵐ ξ ∂box S (active k), vecTest (input S g) ω ξ =
      vecTest g ω ξ • Conv.atom S ξ.1 ξ.2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (active_meas k))] with q hq
    simp only [vecTest,input,drive,freeHeat,scalar,ite_eq_left hq.1.1,one_mul]
  filter_upwards [source_decay _ id _ (hi.integrable one_le_two) measurable_id hm
    (fun _ => hn _ _ _) he hL] with z hx
  intro hz
  exact (hx hz).trans (damped_box L g ω hs z S)

theorem strip_sub (u v : Conv.Space) (S : ℝ≥0) :
    ⇑(u-v) =ᵐ[Clock.spaceTime S] ⇑u - ⇑v :=
  (Lp.coeFn_sub u v).filter_mono (ae_mono (LinearInputs16.time_le S))

theorem strip_add (u v : Conv.Space) (S : ℝ≥0) :
    ⇑(u+v) =ᵐ[Clock.spaceTime S] ⇑u + ⇑v :=
  (Lp.coeFn_add u v).filter_mono (ae_mono (LinearInputs16.time_le S))

theorem strip_smul (q : ℝ) (u : Conv.Space) (S : ℝ≥0) :
    ⇑(q • u) =ᵐ[Clock.spaceTime S] q • ⇑u :=
  (Lp.coeFn_smul q u).filter_mono (ae_mono (LinearInputs16.time_le S))

theorem damped_equation {ω : Ω} {A R Y : Conv.Space} {q : ℝ}
    (hL : 0 ≤ L)
    (ha : ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1, L * ⟪probe hL hz,A⟫ ≤ A z)
    (hr : ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1, L * ⟪probe hL hz,R⟫ ≤ R z)
    (hy : ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1, Y z - L * ⟪probe hL hz,Y⟫ =
        ∫ p, dampKernel L z p * slice g ω p ∂Clock.spaceTime S)
    (he : slice f ω =ᵐ[Clock.spaceTime S] ⇑(A + R - q • Y)) :
    ∀ᵐ z ∂Clock.spaceTime S, -slice f ω z ≤
      q * (∫ p, dampKernel L z p * slice g ω p ∂Clock.spaceTime S) -
      L * (∫ p, dampKernel L z p * slice f ω p ∂Clock.spaceTime S) := by
  filter_upwards [ha,hr,hy,he,strip_time S,strip_sub (A+R) (q • Y) S,
    strip_add A R S,strip_smul q Y S] with z h1 h2 h3 h4 ht h5 h6 h7
  have hi : ⟪probe hL ht.1.le,A+R-q • Y⟫ =
      ∫ p, dampKernel L z p * slice f ω p ∂Clock.spaceTime S :=
    probe_field hL ht.1.le ht.2 _ he
  rw [← hi,← h3 ht.1.le,h4,h5,Pi.sub_apply,h6,h7,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,inner_sub_right,inner_add_right,real_inner_smul_right]
  linarith only [h1 ht.1.le,h2 ht.1.le]

end SHEUnified.TriHeat.JumpBand
end
