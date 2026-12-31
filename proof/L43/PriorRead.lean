import L43.RowsTable

/-! Single-domain variation of constants. All impulses at the prescribed
terminal time are absent from the initial part of this read. All physical
marks at that very time remain in the PRM integral. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}

def priorInput (S : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n)
    (g : ST → ℝ) (ω : Ω) : ℝ :=
  startRead ξ g ω + ∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
    impulseTest g (I.time i ω) (I.mass i ω) else 0

theorem prior_input_le {g h : ST → ℝ} (ht : TestPair g h) (S : ℝ≥0)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    PosLe (priorInput S ξ I g ω) (priorInput S ξ I h ω) := by
  have read (t : ℝ≥0) (η : FiniteMeasure ℝ) : PosLe (massRead g t η) (massRead h t η) :=
    PosLe.integral (ae_of_all η.toMeasure fun y =>
      show PosLe (g (t,y)) (h (t,y)) from ht.le _) (massRead_mem ht.gm ht.gb t η)
  apply (read 0 (ξ ω)).plus
  apply pos_sum
  intro i
  split
  · exact read _ _
  exact ⟨le_rfl,le_rfl⟩

def priorDamped (S : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n)
    (g : ST → ℝ) (ω : Ω) :=
  priorInput S ξ I g ω + markRead (D.N ω) S U δ M c u ω g + residual a δ L S c u ω g

def PriorIdentity (B : TestFamily) (T : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ S ≤ T, ∀ E ∈ ringSets, ∀ᵐ ω ∂P,
    let g := B S (oneSet E)
    rawRead D S U δ M g c u (priorStart S (B S) ξ I (oneSet E)) ω =
      priorDamped D S U δ M L c u ξ I (damped (rate a δ L) S g) ω

def Front (K : RowK) (T : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ᵐ ω ∂P, Integrable (vecTest u ω) (box T univ) ∧
    ∀ᵐ z ∂box T univ, vecTest u ω z =
      (tableInput K (rate a δ L) T ξ I ω z +
        impulses (D.N ω) K (rate a δ L) T U δ M c u ω z) +
      act (box T univ) (fun x y => rebate a δ L c ω x *
        Unified.DotTakeover.L44.spread K (rate a δ L) x y) (vecTest u ω) z

include hu hb hc in
theorem prior_damped_le {g h : ST → ℝ}
    (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (hp : PredictableField F v) (hs : Square P T univ v)
    (hi : ∀ᵐ ω ∂P, Integrable (vecTest v ω) (box T univ))
    (hS : S ≤ T) (ht : TestPair g h) (ho : stripOrder P T u v)
    (hm : ∀ᵐ ω ∂P, DepositOrder (D.N ω) (active S U δ M) c u v ω)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :
    ∀ᵐ ω ∂P, PosLe (priorDamped D S U δ M L c u ξ I g ω)
      (priorDamped D S U δ M L c v ξ I h ω) := by
  have vs : Square P S univ v := hs.mono fun _ e => e.mono_measure (box_mono hS _)
  filter_upwards [marks_le D hu hb hc hd hp vs ht (M := M) hm,
    residual_le hc a hd hn hp hi ht hS ho] with ω h₁ h₂
  exact ((prior_input_le ht S ξ I ω).plus h₁).plus h₂

end Unified.Theory11.BandClosure
