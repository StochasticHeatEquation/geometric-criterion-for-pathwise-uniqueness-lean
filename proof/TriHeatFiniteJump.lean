import TriHeatFinite

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}

variable {p : RootAux.Admissible δ.val γ} {L : ℕ → ScalarField Ω}



theorem weighted_cap (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ)
    (hk : 0 < k) (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : JumpSign D) (i : ℕ) :
    ∃ f, SignedCap D p k ν u (i+1:ℝ) f ∧
      ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice f ω z := by
  let M := (i:ℝ)+1
  have hm : 0 < M := by unfold M; positivity
  let c := correction δ M
  obtain ⟨η,hη,hl⟩ := choose_rate (capOp D k hm 0) c ((constants p).slope k)
  have hr (n : ℕ) : lipRate (capOp D k hm n) c η * (constants p).slope k < 1 := hl
  choose L hL using fun n : ℕ =>
    fixed_exists (capSpec D k hm n).adapt p hk hu hη (hr n) ν
  have hp := pred_glue (L:=L) (fun n => (hL n).good.1)
  have hfix (S : ℝ≥0) : Fixed (capOp D k hm S) p k c η ν u (glue L) := by
    let n := ⌈S⌉₊
    have he : EqualOn P n (glue L) (L n) := glue_eq n fun i hi =>
      (hL i).unique ((hL n).marked_short hk hu hη (by exact_mod_cast hi))
        (capSpec D k hm i).adapt hk hu hη (hr i)
    have hs := ((hL n).transfer (capSpec D k hm n).adapt hk hu hη hp he.symm).marked_short
      hk hu hη (show S ≤ (n:ℝ≥0) from Nat.le_ceil _)
    exact hs
  refine ⟨glue L,?_,?_⟩
  · intro S
    refine ⟨hp,field_square ((hfix S).good.field hη),fun R _ => ?_⟩
    have hs := hfix R
    let f := glue L
    have hf : PredictableField F f := hp
    let N := (capOp D k hm R).vector (input R (gField p k u f))
    have hN := capJump D k hm ((hs.good.gField_mem p hk hu).field hη)
    have hv : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime R]
        mildValue R ν (correction δ M) (gField p k u f) N ω := by
      filter_upwards [hs.eqn,iterate_slice (capSpec D k hm R).adapt p hk hu hη hs.good ν c]
        with ω hx hy
      exact hx.trans hy
    rw [ratio_drive p hk u (glue L) R]
    have hi := drive_mem (active_meas k) freeHeat (ratio_multiplier p hk hu hf)
      hf (field_square (hs.good.field hη)) (le_refl R)
    rw [ratio_drive p hk u f R] at hi
    refine ⟨N,hN,?_⟩
    filter_upwards [hv,cap_drift δ M (pred_gField p k hu hf)
      (fun _ _ _ => NNReal.coe_nonneg _) (fun t ω y => gField_off p k u f t ω) hi]
      with ω hw hd
    have hsub := (Lp.coeFn_sub (N R ω) (vectorDrift δ R (active k) M
      (input R (gField p k u f)) ω)).filter_mono (ae_mono (LinearInputs16.time_le R))
    filter_upwards [hw,hd,hsub,Conv.init_ae R ν] with z hx he hb ha
    rw [hx,hb,Pi.sub_apply,mildValue,Pi.add_apply,Group16Stop.value,ha,he,sub_eq_add_neg]
    rfl
  · intro T
    rcases eq_or_ne T 0 with rfl|ht
    · simp [Clock.spaceTime]
    exact (hfix T).sign (capSpec D k hm T).adapt hk hu hη (cmp k i T hk (Nat.pos_of_ne_zero ht))

theorem Caps.nonnegative_of_each (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u)
    (hn : ∀ i (T : ℕ), ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice (L i) ω z)
    (T : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice (patched D k L) ω z := by
  have all (i : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ capTime D (active_meas k)
      (active_bdd k) i ω → ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice (patched D k L) ω z := by
    filter_upwards [hs.before hk hu T,hn i T] with ω he hl
    intro ht
    rw [← Local20.Cap.map_box] at hl ⊢
    apply Local20.Cap.embedding.ae_map_iff.mpr
    filter_upwards [he i ht, Local20.Cap.embedding.ae_map_iff.mp hl] with z hz hp
    simp only [slice,Local20.Cap.embed,Prod.map_fst,Prod.map_snd,id_eq,Real.toNNReal_coe] at hp ⊢
    exact hp.trans_eq hz
  filter_upwards [cover_time D (active_meas k) (active_bdd k) T,ae_all_iff.mpr all] with ω hx hh
  obtain ⟨i,hi⟩ := hx.exists
  exact hh i hi.le

theorem finite_jump (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : JumpSign D) : ∃ V, Approx (.marked D) p ν u V := by
  choose L hL hn using fun i => weighted_cap D p (Nat.succ_pos i) ν hu cmp
  have hs (i : ℕ) : Caps D p (i+1) ν u (L i) := hL i
  exact ⟨fun i => pos (patched D (i+1) (L i)),fun i =>
    ((hs i).signed (Nat.succ_pos _) hu).stage_of_nonnegative
      ((hs i).nonnegative_of_each (Nat.succ_pos _) hu (hn i))⟩

end SHEUnified.TriHeat
end
