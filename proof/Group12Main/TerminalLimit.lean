import Group12Main.TerminalTight
/- A finite stage may retain some strictly positive gap on every path.
   Estimates are needed only above each fixed positive threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Terminal
local instance : BorelSpace FM := Theory15.stateBorel
local instance : SecondCountableTopology FM := Theory15.stateSecondCountable
attribute [local instance] fm_regular fm_metrizable
variable {X U : ProbabilityMeasure FM} {A L : ℝ} {q : ℕ → Coupling} {p : Coupling}

def readGap (f : ℝ →ᵇ ℝ) (z : FM × FM) : ℝ :=
  (∫ y, f y ∂z.1.toMeasure) - ∫ y, f y ∂z.2.toMeasure

theorem readGap_cont (f : ℝ →ᵇ ℝ) : Continuous (readGap f) :=
  (FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_fst f).sub
    (FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_snd f)

def tail (f : ℝ →ᵇ ℝ) (ε : ℝ) : Set (FM × FM) := {z | ε < readGap f z}

def stages (X U : ProbabilityMeasure FM) (L A : ℝ) : Prop :=
  ∃ (q : ℕ → Coupling) (f : ℝ →ᵇ ℝ),
    (∀ y, 0 ≤ f y) ∧ (∀ y ∈ Icc (-L) L, 1 ≤ f y) ∧
    IsTightMeasureSet (Set.range fun n => (q n).toMeasure.fst) ∧
    IsTightMeasureSet (Set.range fun n => (q n).toMeasure.snd) ∧
    Tendsto (fun n => (q n).map Prod.fst) atTop (𝓝 X) ∧
    Tendsto (fun n => (q n).map Prod.snd) atTop (𝓝 U) ∧
    (∀ n, ∀ᵐ z ∂(q n).toMeasure, z ∈ ordered) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (q n).toMeasure.real (tail f ε) ≤ A + η

def occupiedGap (L : ℝ) : Set (FM × FM) :=
  {z | 0 < (variation z.1 z.2).toMeasure (Icc (-L) L)}

def achieved (X U : ProbabilityMeasure FM) (L A : ℝ) : Prop :=
  ∃ p : Coupling, p.map Prod.fst = X ∧ p.map Prod.snd = U ∧
    (∀ᵐ z ∂p.toMeasure, z ∈ ordered) ∧ p.toMeasure.real (occupiedGap L) ≤ A

theorem ordered_sum {z : FM × FM} (h : z ∈ ordered) : z.1 = z.2 + variation z.1 z.2 := by
  apply Subtype.ext
  rw [add_comm]
  exact (variation_add_of_order h).symm

theorem readGap_pos {z : FM × FM} (h : z ∈ ordered) (e : z ∈ occupiedGap L)
    {f : ℝ →ᵇ ℝ} (fp : ∀ y, 0 ≤ f y) (hi : ∀ y ∈ Icc (-L) L, 1 ≤ f y) :
    0 < readGap f z := by
  have m : 0 < ENNReal.ofReal (∫ y, f y ∂(variation z.1 z.2).toMeasure) :=
    lt_of_lt_of_le e ((f.integrable _).measure_le_integral (.of_forall fp) hi)
  have d := ENNReal.ofReal_pos.mp m
  unfold readGap
  conv_rhs =>
    lhs
    rw [ordered_sum h,FiniteMeasure.toMeasure_add,
      integral_add_measure (f.integrable _) (f.integrable _)]
  rwa [add_sub_cancel_left]

abbrev cofinal : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem transfer_tail (hp : Tendsto q cofinal (𝓝 p)) (ha : 0 ≤ A)
    {f : ℝ →ᵇ ℝ} (e : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (q n).toMeasure.real (tail f ε) ≤ A + η) :
    p.toMeasure (tail f 0) ≤ ENNReal.ofReal A := by
  let W := fun n : ℕ => tail f (1/((n:ℝ)+1))
  have mono : Monotone W := by
    intro n m h z hz
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ (m:ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1)) hz
  have sub : tail f 0 ⊆ ⋃ n, W n := by
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < readGap f z from hz)
    exact mem_iUnion.mpr ⟨n,hn⟩
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top p.toMeasure (W n))]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_forall_pos_le_add fun η hη => ?_
  have le : p.toMeasure (W n) ≤ ENNReal.ofReal (A + η) := by
    refine limit_open hp (isOpen_lt continuous_const (readGap_cont f)) ?_
    filter_upwards [(e (1/((n:ℝ)+1)) (by positivity) η hη).filter_mono
      (Ultrafilter.of_le atTop)] with k hk
    change (q k).toMeasure (W n) ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (q k).toMeasure (W n))]
    exact ENNReal.ofReal_le_ofReal hk
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ha hη.le))

theorem extract (ha : 0 ≤ A) (h : stages X U L A) : achieved X U L A := by
  obtain ⟨q,f,fp,hi,tc,td,hx,hu,ord,eps⟩ := h
  obtain ⟨p,hp⟩ := limit_exists q tc td
  have ho : ∀ᵐ z ∂p.toMeasure, z ∈ ordered := by
    apply ae_iff.mpr
    apply nonpos_iff_eq_zero.mp
    exact limit_open hp ordered_closed.isOpen_compl
      (.of_forall fun n => (ae_iff.mp (ord n)).le)
  refine ⟨p,?_,?_,ho,?_⟩
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q p hp continuous_fst)
      (hx.mono_left (Ultrafilter.of_le atTop))
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q p hp continuous_snd)
      (hu.mono_left (Ultrafilter.of_le atTop))
  have m : occupiedGap L ≤ᵐ[p.toMeasure] tail f 0 :=
    ho.mono fun _ h e => readGap_pos h e fp hi
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono_ae m).trans (transfer_tail hp ha eps))).trans_eq (ENNReal.toReal_ofReal ha)

end SHEUnified.Group12.Terminal
end

#print axioms SHEUnified.Group12.Terminal.transfer_tail
#print axioms SHEUnified.Group12.Terminal.extract
