import Unified.DotTakeover.Group13AbsorbingNoise

/-! A raw restricted driver, with no given ambient PRM on Ω.
The restriction identity of Group13.Band applies to both Hilbert
and scalar integrals on its extension. Only initial events are pulled
back. The scalar integral appearing below lives on the original space. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band SHEClosed.Actual.Tight
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Group13.Absorbing

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem project_initial {Λ : Type*} [l : MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q] (J : Filtration ℝ≥0 l)
    {A B : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable[F 0] B) (hC : C ≠ ∞)
    (h : (law P Q)⁻[fun z => A (orig P Q z) | lifted P Q F J 0] ≤ᵐ[law P Q]
      fun z => C * B (orig P Q z)) :
    P⁻[A | F 0] ≤ᵐ[P] fun w => C * B w := by
  have hb := hB.mono (F.le 0) le_rfl
  have e : P⁻[A | F 0] ≤ᵐ[P] fun w => C * P⁻[B | F 0] w := by
    refine Group13.descend (m := m) (P := P) (a := F 0)
      (a' := lifted P Q F J 0) (F.le 0) (orig_mp P Q) (orig_past P Q F J 0)
      hA hb (U := fun z => A (orig P Q z)) (V := fun z => B (orig P Q z))
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) (K := C) ?_
    intro G hG
    rw [← setLIntegral_condLExp ((lifted P Q F J).le 0) (law P Q)
        (fun z => A (orig P Q z)) hG]
    exact (lintegral_mono_ae (ae_restrict_of_ae h)).trans_eq
      (lintegral_const_mul' _ _ hC)
  rw [condLExp_eq_self (F.le 0) P hB] at e
  exact e

private theorem measurable_restricted_slice {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (f : Ξ × ℝ → ℝ) (x : ℝ)
    (hf : Measurable[mΞ.prod (borel ℝ), borel ℝ] f) :
    Measurable[mΞ, borel ℝ] (fun w => f (w,x)) := by
  have hi : Measurable[mΞ, mΞ] (fun w : Ξ => w) := measurable_id
  have hc : Measurable[mΞ, borel ℝ] (fun _ : Ξ => x) := measurable_const
  have hp : Measurable[mΞ, mΞ.prod (borel ℝ)] (fun w : Ξ => (w,x)) := hi.prodMk hc
  exact Measurable.comp hf hp

set_option maxHeartbeats 8000000 in
private theorem measurable_restricted_heat {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (g : Ξ → ℝ → ℝ) (t x : ℝ) (ht : 0 < t)
    (h0 : Measurable[mΞ.prod (borel ℝ), borel ℝ] (Function.uncurry g)) :
    Measurable[mΞ, borel ℝ] (fun w => heat t (g w) x) := by
  have hj : Measurable[mΞ.prod (borel ℝ), borel ℝ]
      (Function.uncurry (fun w y => heat t (g w) y)) :=
    random_heat_meas (m := mΞ) (g := g) (t := t) h0 ht
  exact measurable_restricted_slice (Function.uncurry (fun w y => heat t (g w) y)) x hj

theorem profile_meas {g : Ω → ℝ → ℝ} {T : ℝ≥0}
    (hT : 0 < T) (k γ x : ℝ)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g)) :
    Measurable[F 0] (fun w => noiseProfile k γ T (heat T (g w) x)) := by
  have hm : Measurable[F 0] (fun w => heat T (g w) x) :=
    @measurable_restricted_heat Ω (F 0) g T x (NNReal.coe_pos.mpr hT) h0
  exact (measurable_const.add (measurable_const.mul (hm.pow_const γ))).ennreal_ofReal

variable [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
    {T : ℝ≥0} {γ : ℝ} {g : Ω → ℝ → ℝ} {c : ℝ≥0 → Ω → ℝ → ℝ} {u : Paths.Field Ω}
    {M : ℝ≥0 → Ω → Conv.Space} {a : Index} {S : Set Point}
    {R : Restricted a S P F}

theorem absorbing_noise_restricted (hT : 0 < T) (x : ℝ)
    (hu : Paths.PredictableField F.predictable u) (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hi : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w)
    (hc : ∀ s w y, 0 ≤ c s w y)
    (hf₀ : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (j : R.IsJump Conv.basis (Conv.integrand T γ u) 0 T M)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w)) :
    jumpCost a γ ≠ ∞ ∧
    (∀ᵐ w ∂P, clock a.val 0 T (pole T x γ u) w ≠ ∞) ∧
    (∃ L, R.IsJump b (pole T x γ u) 0 T L) ∧
    ∀ L, R.IsJump b (pole T x γ u) 0 T L →
      poleBound P F a.val γ (jumpCost a γ) g T x (L T) := by
  let Q := cloudLaw a
  let π := orig P Q
  let F' := lifted P Q F (history a)
  let u' : Paths.Field (Extension P Q) := fun s z => u s (π z)
  let g' := fun z => g (π z)
  let c' := fun s z => c s (π z)
  let M' := fun t z => M t (π z)
  have hp := orig_past P Q F (history a)
  have mp := (orig_mp P Q).quasiMeasurePreserving
  have hu' : Paths.PredictableField F'.predictable u' :=
    Measurable.comp hu (Couple.pred_prod_lift (E := ℝ) hp)
  have h0' : Measurable[(F' 0).prod (borel ℝ)] (Function.uncurry g') :=
    h0.comp ((hp 0).prodMap measurable_id)
  have hc' : ∀ s z y, 0 ≤ c' s z y := fun _ _ _ => hc _ _ _
  have hm : ∀ᵐ w ∂P, clock a.val 0 T (Conv.integrand T γ u) w ≠ ∞ := by
    filter_upwards [hf₀] with w hw using Conv.integrand_clock hu (zero_lt_one.trans a.property.1) hw
  have j' : Jump Conv.basis R.full (Conv.integrand T γ u') 0 T S M' :=
    j.lift (Conv.integrand_pred hu T γ) hm
  obtain ⟨hk,hf',_,hall⟩ := absorbing_noise_jump (F := F') (P := law P Q)
    (u := u') (g := g') (c := c') (M := M') b hT x hu' hl hg' h0'
    (mp.ae hi) hc' (mp.ae hf₀) R.band j' (mp.ae h)
  have hf : ∀ᵐ w ∂P, clock a.val 0 T (pole T x γ u) w ≠ ∞ := by
    obtain ⟨_,hz⟩ := (sections (P := P) (Q := Q) hf').exists
    exact hz
  refine ⟨hk,hf,R.jump_exists b (pole_pred hu T x γ) hf,?_⟩
  intro L jl
  have hA : Measurable (fun w => ‖L T w‖ₑ) := ((jl.1 T).mono (F.le T) le_rfl).eNorm
  exact project_initial (P := P) (F := F) Q (history a) hA
    (profile_meas hT (Unified.Local17.Physical.powerIndex a.val γ) γ x h0) hk
    (hall (fun t z => L t (π z)) (jl.lift (pole_pred hu T x γ) hf))

end Group13.Absorbing

#check Group13.Absorbing.absorbing_noise_restricted
#print axioms Group13.Absorbing.project_initial
#print axioms Group13.Absorbing.absorbing_noise_restricted
