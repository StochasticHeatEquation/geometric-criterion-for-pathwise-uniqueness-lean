import L43.WShiftTable

/-! Absolute-time statement for the joined white field. Local square
integrability suffices to realize the integrals on the original white noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


variable {w : ScalarField Ω} {Z : State Ω}

def WhiteLoad (W : WhiteNoise P F) (c : ScalarField Ω)
    (E : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : GlobalLaw Ω :=
  fun z u X => ∀ t ∈ Ioc z.cut z.last, ∀ φ : ℝ → ℝ, BTest φ →
    let f := (openInterval z.domain).test Wiener t φ
    ∃ H, WhiteRead45 W (segment45 z.cut t c u f) H ∧
      ∀ᵐ ω ∂P, evaluate (X t) φ ω = (massRead f z.cut (X z.cut ω) + E z t φ ω) + H t ω

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem white_local_mem (hp : PredictableField F u) (hs : Square P T univ u) :
    Group16Stop.FieldL2 P F T u := by
  refine ⟨hp,?_⟩
  filter_upwards [hs] with ω hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [← real_time_strip T,
    (he.prodMap (MeasurableEmbedding.id (α := ℝ))).memLp_map_measure_iff]
  change MemLp (fun p : ℝ≥0 × ℝ => u p.1 ω p.2) 2 (box T univ) at hw
  simpa [Function.comp_def,slice] using hw

theorem white_earlier {K : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (he : z.last ≤ l) (g : WhiteLoad W c K z u X) (w : ScalarField Ω) (Z : State Ω) :
    WhiteLoad W c K z (appendAt l u w) (appendAt l X Z) := by
  intro t ht φ hf
  have hi := ht.2.trans he
  have e (f : ℝ≥0 × ℝ → ℝ) :
      segment45 z.cut t c (appendAt l u w) f = segment45 z.cut t c u f := by
    funext q ω y
    by_cases h : q ∈ Ioc z.cut t
    · simp only [segment45,earlier u w (h.2.trans hi),h,ite_true]
    simp [segment45,h]
  dsimp only
  rw [e,earlier X Z hi,earlier X Z (le_self_add.trans he)]
  exact g t ht φ hf

theorem white_absolute {K : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (hI : ValidDomain (some z.domain))
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hp : PredictableField F (appendAt z.cut u w))
    (hs : Square P z.last univ (appendAt z.cut u w))
    (hw : onD (spatialDomain (some z.domain)) w = w)
    (hz : ∀ s, 0 < s → s ≤ z.length → ∀ φ : ℝ → ℝ, BTest φ →
      ∃ N, WhiteRead45 (Shift.white W z.cut) (integrand45 s (later z.cut c) w
          ((openInterval z.domain).test Wiener s φ)) N ∧
        ∀ᵐ ω ∂P, evaluate (Z s) φ ω =
          (massRead ((openInterval z.domain).test Wiener s φ) 0 (X z.cut ω) +
            K z (z.cut+s) φ ω) + N s ω) :
    WhiteLoad W c K z (appendAt z.cut u w) (appendAt z.cut X Z) := by
  intro t ht φ hf
  obtain ⟨s,rfl⟩ := exists_add_of_le ht.1.le
  have hpos : 0 < s := by simpa using ht.1
  have hle : s ≤ z.length := le_of_add_le_add_left ht.2
  let V := openInterval z.domain
  let f := V.test Wiener (z.cut+s) φ
  let U := spatialDomain (some z.domain)
  have hJ := physical W hI ht.2 pc hL hc (white_local_mem hp hs) hf
  obtain ⟨J,hj,h0⟩ := white_segment45 hJ z.cut
  have e : segment45 z.cut (z.cut+s) c (onD U (appendAt z.cut u w)) f =
      segment45 z.cut (z.cut+s) c (appendAt z.cut u w) f := by
    funext q ω y
    by_cases h : q ∈ Ioc z.cut (z.cut+s)
    · obtain ⟨d,rfl⟩ := exists_add_of_le h.1.le
      have hd : 0 < d := by simpa using h.1
      have e' : onD U (appendAt z.cut u w) (z.cut+d) = appendAt z.cut u w (z.cut+d) := by
        change (fun ω => U.indicator (appendAt z.cut u w (z.cut+d) ω)) = _
        rw [after_cut _ _ _ hd]
        exact congrFun hw d
      simp only [segment45,e']
    simp [segment45,h]
  change WhiteRead45 W (segment45 z.cut (z.cut+s) c (onD U (appendAt z.cut u w)) f) J at hj
  rw [e] at hj
  refine ⟨J,hj,?_⟩
  obtain ⟨I,hi,he⟩ := hz s hpos hle φ hf
  have hseg : Shift.shiftH (fun _ => z.cut)
      (segment45 z.cut (z.cut+s) c (appendAt z.cut u w) f) =
      integrand45 s (later z.cut c) w (V.test Wiener s φ) := by
    unfold f
    rw [segment_shift45]
    funext q ω y
    by_cases h : q ∈ Ioc 0 s
    · simp only [integrand45,L44.later,after_cut _ _ _ h.1]
    simp [integrand45,h]
  rw [← hseg] at hi
  filter_upwards [he,h0,white_relative45 hj hi] with ω h1 h2 h3
  rw [after_cut z.cut X Z hpos,earlier X Z (le_refl z.cut),h1,shift_reference,h3 s,h2,
    Pi.zero_apply,sub_zero]

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_absolute
