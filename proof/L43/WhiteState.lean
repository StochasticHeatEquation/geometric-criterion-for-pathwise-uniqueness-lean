import L43.WhiteLaw

/-! Extend ordered square-integrable Borel tests to all bounded Borel
tests, realize adapted measures and retain the original scalar identities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]

variable {R S : (ℝ → ℝ) → Ω → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem borel_pair (hr : ReadLaw P R) (hs : ReadLaw P S)
    (ho : ∀ g : ℝ → ℝ, BTest g → (∀ z, 0 ≤ g z) → MemLp g 2 volume →
      ∀ᵐ ω ∂P, 0 ≤ R g ω ∧ R g ω ≤ S g ω)
    (hf : BTest f) (hn : ∀ z, 0 ≤ f z) :
    ∀ᵐ ω ∂P, 0 ≤ R f ω ∧ R f ω ≤ S f ω := by
  obtain ⟨hm,M,hM⟩ := hf
  have h : BP (Borel.trunc f) f M :=
    ⟨Borel.trunc_meas hm,Borel.trunc_le hM,hm,fun z => tendsto_const_nhds.congr'
      ((Borel.trunc_event f z).mono fun _ e => e.symm)⟩
  have hx (k) := ho _ ⟨h.meas k,M,h.bound k⟩ (fun z => by
    by_cases he : z ∈ Icc (-(k:ℝ)) k
    · simpa [Borel.trunc,he] using hn z
    simp [Borel.trunc,he]) (Borel.trunc_mem hm hM k)
  obtain ⟨k,hk,hl⟩ := hr.limit h
  have h' : BP (fun n => Borel.trunc f (k n)) f M :=
    ⟨fun n => h.meas _,fun n => h.bound _,hm,fun z => (h.lim z).comp hk.tendsto_atTop⟩
  obtain ⟨l,hll,hl'⟩ := hs.limit h'
  filter_upwards [hl,hl',ae_all_iff.mpr hx] with ω hw hw' he
  have ht := hw.comp hll.tendsto_atTop
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun n => (he (k (l n))).1),
    le_of_tendsto_of_tendsto ht hw' (Eventually.of_forall fun n => (he (k (l n))).2)⟩

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem represent_pair
    (hr : ReadLaw P R) (hs : ReadLaw P S)
    (hm : ∀ f, BTest f → Measurable[F t] (R f))
    (hn : ∀ f, BTest f → Measurable[F t] (S f))
    (ho : ∀ g : ℝ → ℝ, BTest g → (∀ z, 0 ≤ g z) → MemLp g 2 volume →
      ∀ᵐ ω ∂P, 0 ≤ R g ω ∧ R g ω ≤ S g ω) :
    ∃ X Y : Ω → FiniteMeasure ℝ,
      Measurable[F t] X ∧ Measurable[F t] Y ∧ (∀ᵐ ω ∂P, (X ω).toMeasure ≤ (Y ω).toMeasure) ∧
      (∀ f, BTest f → evaluate X f =ᵐ[P] R f) ∧ (∀ f, BTest f → evaluate Y f =ᵐ[P] S f) := by
  have ht (s : Set ℝ) (he : s ∈ ringSets) := borel_pair hr hs ho
    (one_test (ring_meas he)) (fun z => by by_cases h : z ∈ s <;> simp [oneSet,h])
  obtain ⟨X,hX,_,hr'⟩ := represent_read hr (fun s he => hm _ (one_test (ring_meas he)))
    (fun s he => (ht s he).mono fun _ h => h.1)
  obtain ⟨Y,hY,_,hs'⟩ := represent_read hs (fun s he => hn _ (one_test (ring_meas he)))
    (fun s he => (ht s he).mono fun _ h => h.1.trans h.2)
  refine ⟨X,Y,hX,hY,ae_measure_order ?_,hr',hs'⟩
  intro d
  have hd : BTest (setTest d) := ⟨setTest_meas d,1,fun x => (setTest_bounds d x).2⟩
  filter_upwards [hr' _ hd,hs' _ hd,borel_pair hr hs ho hd (fun x => (setTest_bounds d x).1)]
    with ω he he' ho'
  exact he.le.trans (ho'.2.trans he'.symm.le)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem reading_meas (C : Integral P F T) (ha : ScalarAdapted C)
    (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) (hZ : KnownRead P F t Z)
    (f : ℝ → ℝ) (hf : BTest f) :
    Measurable[F t] (reading C hO b u t Z f) := by
  have hm := hZ.1 f hf
  obtain ⟨hf,_,hf'⟩ := hf
  exact hm.add (ha _ (test_input (analyticRows_dom O hO) (spatialDomain_meas O)
    hf hf' t hb hu) t ht)

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.represent_pair
