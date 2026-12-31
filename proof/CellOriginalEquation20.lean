import CellUsual20
import Unified.Theory11.Band
import Unified.Theory11.Simple
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
open Unified.Theory11
namespace SHEUnified.G20Desc
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {α : Unified.Stable.Index} {R : Measure Ξ} [IsProbabilityMeasure R] {H : Filtration ℝ≥0 mΞ}
  {D : Finset ℤ} {Z : Ω → Cells D} {M : MarkedPRM α R H} {π : Ξ → Ω}
  {C : ↥D → Set ℝ}

/-- The raw marks are simple almost surely. -/
private lemma simple_input (N : MarkedPRM α P F) : ∀ᵐ ω ∂P, SimpleInput (N.N ω) := by
  filter_upwards [N.atomic_support,N.all_atoms_ge_one,time_simple N,
    time_inj N MeasurableEmbedding.id] with ω ha hu hs hj
  refine ⟨ha,?_,?_⟩
  · intro p ht hp
    exact le_antisymm ((measure_mono (singleton_subset_iff.mpr rfl)).trans
      (hs p.1 ht)) (hu p hp)
  · intro p q hp hq he
    exact hj hp hq (congrArg NNReal.toReal he)

/-- Pathwise jump rule, also for random integrands. -/
theorem random_jumps (N : MarkedPRM α P F) {h : Ω → Point → ℝ} {x : Ω → Trace}
    (hm : ∀ᵐ ω ∂P, Measurable (h ω))
    (hi : Unified.Stable.IsIntegral N h (fun t ω => x ω t))
    (hx : ∀ᵐ ω ∂P, IsCadlag (x ω)) :
    ∀ᵐ ω ∂P, JumpLaw (N.N ω) (h ω) (x ω) := by
  have hu (k : ℕ) : ∀ᵐ ω ∂P, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᶠ n in atTop, ∀ v ≤ (k:ℝ≥0),
        |primitive α (N.N ω) (h ω) (j n) v - x ω v| ≤ (1/2:ℝ)^n := by
    obtain ⟨j,hj,he⟩ := ucp_subsequence (P := P) (T := (k:ℝ≥0))
      (f := fun n t ω => primitive α (N.N ω) (h ω) n t) (g := fun t ω => x ω t) (hi k)
    exact he.mono fun ω hw => ⟨j,hj,hw⟩
  filter_upwards [hx,hm,simple_input N,N.finite_on_exhaustion,ae_all_iff.mpr hu] with ω hc hω hs hn he
  exact jumpLaw_of_primitive hs hc (intensity α) (h ω) (primitive α (N.N ω) (h ω))
    (fun n t => primitive_jump (a := α) (N := N.N ω) (n := n) (hn n).ne hω t) he

lemma Realizes.lift (r : Realizes P F Z C M π) {B : Ω → Prop} (h : ∀ᵐ ω ∂P, B ω) :
    ∀ᵐ ξ ∂R, B (π ξ) := by
  rw [ae_iff,← r.outer] at h
  exact ae_iff.mpr h

theorem Realizes.projected (r : Realizes P F Z C M π) (i : ↥D)
    (hc : MeasurableSet (C i)) (cz : ∀ᵐ ω ∂P, IsCadlag (Z ω i)) :
    ∀ᵐ ξ ∂R, project (C i) (M.N ξ) = points (Z (π ξ) i) := by
  have hj := random_jumps M (h := fun _ => siteField (C i)) (x := fun ξ => Z (π ξ) i)
    (ae_of_all _ fun _ => siteField_meas hc) (r.integral i) (r.lift cz)
  filter_upwards [simple_input M,M.sigmaFinite_ae,hj] with ξ hs hf hq
  exact jump_projection hs hq

abbrev VectorPath (D : Finset ℤ) := ℝ≥0 → State D
def zone (L : Model D) (i : ↥D) := Ico (cell L i) (cell L i + L.l)

def scalar (L : Model D) (i : ↥D) (x : VectorPath D) (q : TM) : ℝ :=
  L.e i * L.b (Function.leftLim x q.1 i) * q.2 / L.l

lemma zone_meas (L : Model D) (i : ↥D) : MeasurableSet (zone L i) := measurableSet_Ico
lemma zone_fin (L : Model D) (i : ↥D) : volume (zone L i) ≠ ∞ := by
  rw [zone,Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

lemma scalar_meas (L : Model D) (i : ↥D) {x : VectorPath D} (hx : IsCadlag x) :
    Measurable (scalar L i x) := by
  have hl : IsLeftContinuous (Function.leftLim x) :=
    isLeftContinuous_iff_continuousWithinAt_Iic.mpr fun t =>
      continuousWithinAt_leftLim_Iic (hx.tendsto_nhdsLT_leftLim t)
  obtain ⟨k,hk⟩ := L.lip
  exact ((measurable_const.mul (hk.continuous.measurable.comp
    ((measurable_pi_apply i).comp (hl.measurable.comp measurable_fst)))).mul measurable_snd).div_const _

def rawSite (L : Model D) (i : ↥D) (X : Ω → VectorPath D) (p : Ω × Point) :=
  place (zone L i) (scalar L i (X p.1)) p.2

def cellClip (α : Unified.Stable.Index) (L : Model D) (i : ↥D)
    (Z : Ω → Cells D) (X : Ω → VectorPath D) :=
  cellApproximants α (zone L i) (fun ω => Z ω i) (fun ω => scalar L i (X ω))

/-- The equation on the original probability space. It refers to no auxiliary
mark. The integral is the full UCP limit of the clipped compensated sums. -/
structure CellBeyond (α : Unified.Stable.Index) (L : Model D) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0)
    (a : Ω → State D) (X : Ω → VectorPath D) : Prop where
  adapted : Adapted F (fun t ω => X ω t)
  paths : ∀ᵐ ω ∂P, IsCadlag (X ω)
  start : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = ↑s → X ω s = a ω
  equation : ∀ i : ↥D, ∃ I : Ω → Trace, UCP P (cellClip α L i Z X) I ∧
    (∀ᵐ ω ∂P, IsCadlag (I ω)) ∧
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, τ ω ≤ ↑s → s ≤ t →
      X ω t i = X ω s i + (∫ v in Ioc s t, heat L (X ω v) i ∂clock) + (I ω t - I ω s)

variable {τ : Ω → WithTop ℝ≥0} {a : Ω → State D}
  {L : Model D} {X : Ω → VectorPath D} {Y : Ξ → VectorPath D}

lemma Realizes.stop (r : Realizes P F Z C M π) (hτ : IsStoppingTime F τ) :
    IsStoppingTime H (τ ∘ π) := fun t => r.past t (hτ t)

lemma Realizes.initial (r : Realizes P F Z C M π) (hτ : IsStoppingTime F τ)
    (ha : Measurable[hτ.measurableSpace] a) :
    Measurable[(r.stop hτ).measurableSpace] (a ∘ π) := by
  intro A hA
  obtain ⟨hb,hc⟩ := (hτ.measurableSet _).mp (ha hA)
  have hp : Measurable[⨆ t, H t,⨆ t, F t] π := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_iSup]
    exact iSup_le fun t => (r.past t).comap_le.trans (le_iSup (fun v => H v) t)
  exact ((r.stop hτ).measurableSet _).mpr ⟨hp hb,fun t => r.past t (hc t)⟩

def SiteEq (L : Model D) (i : ↥D) (s₀ : WithTop ℝ≥0) (x : VectorPath D) (I : Trace) :=
  ∀ s t : ℝ≥0, s₀ ≤ ↑s → s ≤ t →
    x t i = x s i + (∫ v in Ioc s t, heat L (x v) i ∂clock) + (I t - I s)

/-- The same equation for arbitrary original candidates, in both directions.
A marked primitive for Y is supplied by the project's whole_integral, independently
of whether the equation is known on either space. -/
theorem Realizes.equation_iff (r : Realizes P F Z (zone L) M π) (i : ↥D)
    (cz : ∀ᵐ ω ∂P, IsCadlag (Z ω i)) (cx : ∀ᵐ ω ∂P, IsCadlag (X ω))
    (he : ∀ᵐ ξ ∂R, Y ξ = X (π ξ)) {I : ℝ≥0 → Ξ → ℝ}
    (hi : Compensated M (rawSite L i Y) I) (ci : ∀ᵐ ξ ∂R, IsCadlag (fun t => I t ξ)) :
    (∀ᵐ ξ ∂R, SiteEq L i (τ (π ξ)) (Y ξ) (fun t => I t ξ)) ↔
    ∃ J : Ω → Trace, UCP P (cellClip α L i Z X) J ∧
      (∀ᵐ ω ∂P, IsCadlag (J ω)) ∧ (∀ᵐ ω ∂P, SiteEq L i (τ ω) (X ω) (J ω)) := by
  have : H.IsComplete R := r.complete
  have hj := r.projected i (zone_meas L i) cz
  have hm : ∀ᵐ ξ ∂R, Measurable (scalar L i (X (π ξ))) :=
    (r.lift cx).mono fun _ h => scalar_meas L i h
  have hg : ∀ᵐ ξ ∂R, ∀ q, rawSite L i Y (ξ,q) = place (zone L i)
      (scalar L i (X (π ξ))) q := by
    filter_upwards [he] with ξ eq q
    simp only [rawSite,eq]
  constructor
  · intro eq
    obtain ⟨J,hj',he',hc'⟩ := integral_descends (x := fun ω => Z ω i)
      (h := fun ω => scalar L i (X ω)) (zone_meas L i) (zone_fin L i) r.outer hj hm hg hi ci
    refine ⟨J,hj',hc',reflect_ae r.outer ?_⟩
    filter_upwards [he,eq,he'] with ξ hx hq hv
    rwa [hx,show (fun t => I t ξ) = J (π ξ) from funext hv] at hq
  · rintro ⟨J,hj',_,hq⟩
    have ht := (full_primitive_iff (N := M) (x := fun ω => Z ω i)
      (h := fun ω => scalar L i (X ω)) (g := rawSite L i Y)
      (I := fun t ξ => J (π ξ) t) (J := J) (zone_meas L i) (zone_fin L i)
      r.outer hj hm hg hi.predictable hi.localCost (ae_of_all _ fun _ _ => rfl)).mpr hj'
    filter_upwards [he,hi.isIntegral.unique ht,r.lift hq] with ξ hx hv hq'
    rw [hx,show (fun t => I t ξ) = J (π ξ) from funext hv]
    exact hq'

#check random_jumps
#print axioms random_jumps
#check Realizes.projected
#print axioms Realizes.projected
#check scalar_meas
#print axioms scalar_meas
#check CellBeyond.mk
#print axioms CellBeyond.mk
#check Realizes.stop
#print axioms Realizes.stop
#check Realizes.initial
#print axioms Realizes.initial
#check Realizes.equation_iff
#print axioms Realizes.equation_iff
end SHEUnified.G20Desc
end
