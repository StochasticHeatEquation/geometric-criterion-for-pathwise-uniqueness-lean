import L44.PathTerms

/-! A deterministic, noise-independent formulation of the residual
single-domain identity. The external data may have either sign. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

def PathIdentity (K : RowK) (B : TestFamily) (T : ℝ≥0) (d : ℝ) (g : Test) : Prop :=
  ∀ (η : FiniteMeasure ℝ) (μ : Measure Point), IsFiniteMeasure μ →
    ∀ (f : Point → ℝ) (j w : Test), Integrable f μ →
    Integrable g (box T univ) → Integrable j (box T univ) → Integrable w (box T univ) →
    (∀ᵐ z ∂box T univ, w z = birthTotal η T μ f g K 0 z - act (box T univ) (spread K 0) j z) →
    let k := fun x => d * w x - j x
    (∀ᵐ z ∂box T univ, w z = birthTotal η T μ f g K d z + act (box T univ) (spread K d) k z) ∧
    ∀ S ≤ T, ∀ E ∈ ringSets,
      let φ := B S (oneSet E)
      let ψ := damped d S φ
      testTotal η T μ f g φ - (∫ x, j x * φ x ∂box T univ) =
        testTotal η T μ f g ψ + ∫ x, k x * ψ x ∂box T univ

omit [IsProbabilityMeasure P] m in
theorem change_charge (a : Index) (δ L : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω)
    (d : ℝ) (z x : ST) (K : RowK) :
    (rate a δ L * vecTest u ω x - charge a δ c u ω x) * spread K d x z =
      vecTest u ω x * (rebate a δ L c ω x * spread K d x z) := by
  unfold charge rebate
  ring

include hu hc in
theorem change_read {f : Test} (δ M : ℝ) (hS : S ≤ T) (h : beforeTest S f)
    (ξ : Law Ω) (q : Emission Ω) (u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω)
    (he :
      let μ := (D.N ω).restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)
      let g := fun p => q (ω,p)
      let k := fun x => rate a δ L * vecTest u ω x - charge a δ c u ω x
      let ψ := damped (rate a δ L) S f
      testTotal (ξ ω) T μ (deposit c u ω) g f - (∫ x, charge a δ c u ω x * f x ∂box T univ) =
        testTotal (ξ ω) T μ (deposit c u ω) g ψ + ∫ x, k x * ψ x ∂box T univ) :
    rawRead D S U δ M f c u (funded ξ q S f) ω =
      adjusted D S U δ M L c u ξ q (damped (rate a δ L) S f) ω := by
  dsimp only at he
  rw [cut_total hu hS h _ _ _ ξ q,charge_read hu hc a δ hS h,
    cut_total hu hS (h.damp _) _ _ _ ξ q,cut_box _ hS (h.damp _)] at he
  unfold rawRead adjusted residual
  refine Eq.trans ?_ (he.trans ?_)
  · congr 2
    apply integral_congr_ae
    filter_upwards with p
    simp only [markTest,deposit,weighted,scalarRead,backward,smul_eq_mul,mul_assoc]
  · congr 1
    apply integral_congr_ae
    filter_upwards with p
    unfold charge remainder rebate
    rw [← sub_mul]

include hu hb hc in
theorem variation_of_path (hq : Density F P T q)
    (hk : ∃ θ, Rows (box T univ) θ (spread K 0))
    (ht : ∀ S φ, beforeTest S (B S φ))
    (h : ∀ d : ℝ, 0 < d → ∀ᵐ ω ∂P, PathIdentity K B T d (fun p => q (ω,p))) :
    Variation D K B T U L c q := by
  intro M δ hd _ u ξ hp hs he
  have hi := rawField_l1 D hu hb hc hd hp hs hq hk he
  let d := rate a δ L
  have hpath : ∀ᵐ ω ∂P,
      (∀ᵐ z ∂box T univ, vecTest u ω z =
        origins (D.N ω) K d T U δ M c u ξ q ω z +
        act (box T univ) (fun x y => rebate a δ L c ω x * spread K d x y)
          (vecTest u ω) z) ∧
      ∀ S ≤ T, ∀ E ∈ ringSets,
        let f := B S (oneSet E)
        rawRead D S U δ M f c u (funded ξ q S f) ω =
          adjusted D S U δ M L c u ξ q (damped d S f) ω := by
    filter_upwards [he,hi,hq.mass,charge_mem hu hb hc a δ hp hs,
      marks_finite D hu hb T hd M,deposit_mem D hu hb hc hd M hp hs,
      h d (rate_pos a hd hc.nonneg)] with ω hw hi' hq' hj hf hv hl
    let μ := (D.N ω).restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)
    have ha : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact hf⟩
    obtain ⟨hfield,hread⟩ := hl (ξ ω) μ ha _ _ _ hv hq' hj hi' hw
    constructor
    · filter_upwards [hfield] with z hz
      refine hz.trans (congrArg (origins (D.N ω) K d T U δ M c u ξ q ω z + ·) ?_)
      apply integral_congr_ae
      filter_upwards with x
      exact change_charge a δ L c u ω d z x K
    intro S hS E hE
    exact change_read D hu hc δ M hS (ht S _) ξ q u ω (hread S hS E hE)
  exact ⟨(hi.and hpath).mono fun _ e => ⟨e.1,e.2.1⟩,fun S hS E hE =>
    hpath.mono fun _ e => e.2 S hS E hE⟩

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.change_read
#print axioms Unified.DotTakeover.L44.variation_of_path
