import SHEUnified.R3.SquareRemoval

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ}

/-- Fields supplied by the nonexplosion theorem. The sample space may
vary with the cutoff. There is no moment assumption on the chain. -/
structure LatticeRealization (L : Model D) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  F : Filtration ℝ≥0 space
  N : ℤ → Ω → Measure Raw
  V : Start D → ChainField Ω
  W : Start D → ChainField Ω
  prob : IsProbabilityMeasure P
  complete : F.IsComplete P
  common : CommonDriver L P F N
  family : StrongFamily L P F N V W

theorem realization_exists (L : Model D) : Nonempty (LatticeRealization L) := by
  obtain ⟨_,hp,_,hc,_,_,C,_,V,W,H⟩ :=
    nonexplosive_lattice_dual D L.l L.α L.ε L.hl L.hα L.hε L.e L.binary L.κ L.moment
  let δ := endless L
  let P := Source.Lift.prob D δ
  let F := Source.Lift.usual P
    (Source.Lift.recorded (Source.Lift.projection_preserving D δ).measurable)
  let N := Source.Lift.driver (Source.Lift.projection D δ)
  exact ⟨{ Ω := Source.Lift.Outcome D δ, space := inferInstance, P := P, F := F,
           N := N, V := V, W := W, prob := hp, complete := hc, common := C, family := H }⟩

def expectedMassSq {L : Model D} (Y : LatticeRealization L) (x : Start D) (v : ℝ≥0) : ℝ :=
  letI := Y.space
  ∫ ω, (L.l * ∑ i ∈ D, Y.V x (v,ω) i) ^ 2 ∂Y.P

def integrableMassSq {L : Model D} (Y : LatticeRealization L) (x : Start D) (v : ℝ≥0) : Prop :=
  letI := Y.space
  Integrable (fun ω => (L.l * ∑ i ∈ D, Y.V x (v,ω) i) ^ 2) Y.P

def quadraticModel (D : Finset ℤ) (l : ℝ) (hl : 0 < l) (e : ℤ → ℝ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (κ : Measure ℝ)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (κ.restrict (Ioi 0))) (ε : ↥(Ioi (0 : ℝ))) :
    Model D :=
  ⟨l,ε.val,2,hl,ε.property,one_lt_two,e,he,κ,(cut_moments hκ ε.property).1⟩

theorem realized_mass_square {L : Model D} (Y : LatticeRealization L) (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0))) (x : Start D)
    {v T : ℝ≥0} (hv : v ≤ T) :
    integrableMassSq Y x v ∧ expectedMassSq Y x v ≤
      (L.l * ∑ i ∈ D, x.val i) ^ 2 * Real.exp ((T : ℝ) / L.l * fullSecond L.κ) := by
  letI := Y.space
  letI := Y.prob
  letI := Y.complete
  exact square_mass_uniform Y.common Y.family hα hκ x hv

/-- Uniform second moment of the finite lattice dual at exponent two.
There is a simultaneous selection over all positive cutoffs. The bound
holds for every selection and all times in the closed interval [0,T].
The first moment above each cutoff is derived from the second moment. -/
theorem dual_cutoff_mass_square (D : Finset ℤ) (l : ℝ) (hl : 0 < l)
    (e : ℤ → ℝ) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (κ : Measure ℝ) (hκ : Integrable (fun z : ℝ => z ^ 2) (κ.restrict (Ioi 0)))
    (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i) (T : ℝ≥0) :
    let L := quadraticModel D l hl e he κ hκ
    let x : Start D := ⟨f,hf⟩
    let B := (l * ∑ i ∈ D, f i) ^ 2 *
      Real.exp ((T : ℝ) / l * ∫ z in Ioi (0 : ℝ), z ^ 2 ∂κ)
    Nonempty (∀ ε : ↥(Ioi (0 : ℝ)), LatticeRealization (L ε)) ∧
      ∀ Y : ∀ ε : ↥(Ioi (0 : ℝ)), LatticeRealization (L ε),
        (∀ ε, ∀ v ≤ T, integrableMassSq (Y ε) x v ∧ expectedMassSq (Y ε) x v ≤ B) ∧
        (⨆ ε : ↥(Ioi (0 : ℝ)), ⨆ v : ↥(Iic T), expectedMassSq (Y ε) x v.val) ≤ B := by
  let L := quadraticModel D l hl e he κ hκ
  let x : Start D := ⟨f,hf⟩
  letI : Nonempty ↥(Ioi (0 : ℝ)) := ⟨⟨1,mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)⟩⟩
  letI : Nonempty ↥(Iic T) := ⟨⟨T,mem_Iic.mpr le_rfl⟩⟩
  refine ⟨⟨fun ε => Classical.choice (realization_exists (L ε))⟩,?_⟩
  intro Y
  have h (ε : ↥(Ioi (0 : ℝ))) (v : ℝ≥0) (hv : v ≤ T) :=
    realized_mass_square (Y ε) rfl hκ x hv
  exact ⟨h,ciSup_le fun ε => ciSup_le fun v => (h ε v.val v.property).2⟩

end SHEUnified.R3
