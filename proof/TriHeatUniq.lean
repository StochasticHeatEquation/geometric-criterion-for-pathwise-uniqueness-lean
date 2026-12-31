import TriHeatCut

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

def EqualOn (P : Measure Ω) (S : ℝ≥0) (f g : ScalarField Ω) : Prop :=
  ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S] slice g ω

omit [IsProbabilityMeasure P] in
theorem EqualOn.symm (h : EqualOn P S f g) : EqualOn P S g f :=
  h.mono fun _ e => e.symm

omit [IsProbabilityMeasure P] in
theorem EqualOn.trans {l : ScalarField Ω} (h : EqualOn P S f g) (k : EqualOn P S g l) :
    EqualOn P S f l :=
  (h.and k).mono fun _ e => e.1.trans e.2

omit [IsProbabilityMeasure P] in
theorem EqualOn.short (he : EqualOn P R f g) (hl : S ≤ R) : EqualOn P S f g :=
  he.mono fun _ e => e.filter_mono (ae_mono (time_le hl))

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.transfer (hf : Weighted P F S η f) (hp : PredictableField F g)
    (he : EqualOn P S f g) : Weighted P F S η g :=
  ⟨hp,by rw [← norm_congr he]; exact hf.2⟩

theorem EqualOn.norm_zero (he : EqualOn P S f g) : normη P S η (f-g) = 0 := by
  have he' : EqualOn P S (f-g) 0 := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with z hz
    exact sub_eq_zero.mpr hz
  rw [norm_congr he']
  simp [normη,LinearInputs16.energy,LinearInputs16.cost,slice]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem equal_of_zero (hf : PredictableField F f) (hg : PredictableField F g)
    (he : normη P S η (f-g) = 0) : EqualOn P S f g := by
  have : SFinite (Clock.spaceTime S) := by unfold Clock.spaceTime; infer_instance
  rw [norm_eq (pred_sub hf hg),eLpNorm_eq_zero_iff two_ne_zero] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hw
  filter_upwards [hw] with z hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (wp _ _).ne')

variable {c : ℝ} {B : Integral P F S}

structure Fixed (B : Integral P F S) (h : RootAux.Admissible a γ) (k : ℕ)
    (c η : ℝ) (ν : FiniteMeasure ℝ) (u : Paths.Field Ω) (f : ScalarField Ω) : Prop where
  good : Weighted P F S η f
  eqn : EqualOn P S f (iterateField B h k c ν u f)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem fixed_exists (ha : ScalarAdapted B) (h : RootAux.Admissible a γ)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (hl : lipRate B c η * (constants h).slope k < 1) (ν : FiniteMeasure ℝ) :
    ∃ f, Fixed B h k c η ν u f := by
  obtain ⟨f,hf,he⟩ := predictable_fixed (P:=P) (F:=F) (S:=S) (η:=η)
    (iterateField B h k c ν u) (fun _ => iterate_weighted ha h hk hu hη)
    _ (Real.toNNReal_lt_one.mpr hl) (fun _ _ => iterate_diff ha h hk hu hη)
  exact ⟨f,hf,he⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Fixed.unique (hf : Fixed B h k c η ν u f) (hg : Fixed B h k c η ν u g)
    (ha : ScalarAdapted B) (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hη : 0 < η) (hl : lipRate B c η * (constants h).slope k < 1) : EqualOn P S f g := by
  have he : EqualOn P S (f-g)
      (iterateField B h k c ν u f - iterateField B h k c ν u g) :=
    (hf.eqn.and hg.eqn).mono fun _ e => e.1.sub e.2
  apply equal_of_zero (η:=η) hf.good.1 hg.good.1
  by_contra hn
  have hx := ENNReal.mul_lt_mul_left hn (hf.good.sub hg.good).2 (ENNReal.ofReal_lt_one.mpr hl)
  rw [one_mul] at hx
  exact (lt_irrefl _) ((norm_congr he).le.trans_lt
    ((iterate_diff (ν:=ν) ha h hk hu hη hf.good hg.good).trans_lt hx))

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Fixed.transfer (hf : Fixed B h k c η ν u f) (ha : ScalarAdapted B) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (pg : PredictableField F g) (he : EqualOn P S f g) :
    Fixed B h k c η ν u g := by
  have hg := hf.good.transfer pg he
  refine ⟨hg,he.symm.trans (hf.eqn.trans ?_)⟩
  apply equal_of_zero (η:=η) (iterate_weighted ha h hk hu hη hf.good).1
    (iterate_weighted ha h hk hu hη hg).1
  apply le_bot_iff.mp
  exact (iterate_diff ha h hk hu hη hf.good hg).trans (by rw [he.norm_zero,mul_zero]; exact le_rfl)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem iterate_slice (ha : ScalarAdapted B) (h : RootAux.Admissible a γ) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (hf : Weighted P F S η f) (ν : FiniteMeasure ℝ) (c : ℝ) :
    ∀ᵐ ω ∂P, slice (iterateField B h k c ν u f) ω =ᵐ[Clock.spaceTime S]
      mildValue S ν c (gField h k u f) (B.vector (input S (gField h k u f))) ω := by
  have hg := (hf.gField_mem h hk hu).field hη
  filter_upwards [(maps B ha freeRows (scalar_mul F 1) (scalar_mul F c) hg).2] with ω hx
  exact (heat_eq S ν ω).add hx

theorem iterate_white (W : WhiteNoise P F) (h : RootAux.Admissible a γ) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hη : 0 < η)
    (hf : Weighted P F S η f) (ν : FiniteMeasure ℝ) :
    ∀ᵐ ω ∂P, slice (iterateField (WalshLine.integral W S) h k 0 ν u f) ω =ᵐ[Clock.spaceTime S]
      (slice (heat Ω ν) ω + ⇑(WalshLine.vector W S (input S (gField h k u f)) S ω)) := by
  filter_upwards [iterate_slice (WalshLine.spec W S).adapt h hk hu hη hf ν 0] with ω he
  filter_upwards [he,heat_eq S ν ω] with z hz he'
  rw [hz,Pi.add_apply,he']
  simp [mildValue,Group16Stop.value,Group16Stop.drift,slice,scalar,WalshLine.integral]

end SHEUnified.TriHeat
end
