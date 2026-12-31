import JointTransport.RigidBox

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}


open SHEClosed.Actual

/-- The ambient space of the upstream fixed-control law, without
a sign restriction on the entire L¹loc space. -/
abbrev PhysicalSlice := (BoxTight.LocalL1 × BoxTight.LocalL1) × (ℝ≥0 × ℝ≥0)

def ambientProfile (p : Profile) : BoxTight.LocalL1 := ⟨p.val,read p,read_cut p⟩
def ambientSlice (z : Slice) : PhysicalSlice :=
  ((ambientProfile z.1.1,ambientProfile z.1.2),z.2.1.toNNReal,z.2.2.toNNReal)

theorem ambientProfile_cont : Continuous ambientProfile := by
  have e : Topology.IsInducing (fun y : BoxTight.LocalL1 => (y.val : BoxTight.Blocks)) :=
    ⟨rfl⟩
  exact e.continuous_iff.mpr continuous_subtype_val

theorem ambientProfile_left (p : Profile) : positiveProfile (ambientProfile p) = p := by
  apply Subtype.ext
  funext n
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (p.val n),read_cut p n,
    ae_restrict_of_ae (μ := volume) (s := window n) (read_pos p).2] with x hx hp hn
  exact hx.trans (max_eq_left (hp.symm ▸ hn))

theorem ambientSlice_cont : Continuous ambientSlice :=
  ((ambientProfile_cont.comp (continuous_fst.comp continuous_fst)).prodMk
    (ambientProfile_cont.comp (continuous_snd.comp continuous_fst))).prodMk
    ((continuous_real_toNNReal.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_snd)))

theorem push_limit {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
    (lim : Tendsto Q atTop (𝓝 R)) :
    Tendsto (fun n => (Q n).map ambientSlice) atTop (𝓝 (R.map ambientSlice)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ R lim ambientSlice_cont

/-- An ambient representative may be any function with the prescribed
window restrictions. -/
def representsProfile (p : BoxTight.LocalL1) (g : ℝ → ℝ) :=
  ∀ n, ⇑(p.val n) =ᵐ[BoxTight.measure n] g

theorem representsProfile.unique {p : BoxTight.LocalL1} {g h : ℝ → ℝ}
    (a : representsProfile p g) (b : representsProfile p h) : g =ᵐ[volume] h := by
  have he (n : ℕ) : ∀ᵐ x ∂volume, x ∈ window n → g x = h x :=
    (ae_restrict_iff' (show MeasurableSet (window n) from measurableSet_Icc)).mp
      ((a n).symm.trans (b n))
  filter_upwards [ae_all_iff.mpr he] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  exact hx n (abs_le.mp hn)

theorem transform_measure_eq {p : Profile} {g : ℝ → ℝ}
    (a : representsProfile (ambientProfile p) g) (γ : ℝ) (f : ℝ → ℝ) :
    density (transform γ f g) = density (transform γ f (read p)) := by
  apply withDensity_congr_ae
  filter_upwards [a.unique (show representsProfile (ambientProfile p) (read p)
    from read_cut p)] with x hx
  simp only [transform,hx]

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.PhysicalSlice
#print axioms Unified.JointTransport.Rigidity.PhysicalSlice
#check @Unified.JointTransport.Rigidity.ambientProfile
#print axioms Unified.JointTransport.Rigidity.ambientProfile
#check @Unified.JointTransport.Rigidity.ambientSlice
#print axioms Unified.JointTransport.Rigidity.ambientSlice
#check @Unified.JointTransport.Rigidity.ambientProfile_cont
#print axioms Unified.JointTransport.Rigidity.ambientProfile_cont
#check @Unified.JointTransport.Rigidity.ambientProfile_left
#print axioms Unified.JointTransport.Rigidity.ambientProfile_left
#check @Unified.JointTransport.Rigidity.ambientSlice_cont
#print axioms Unified.JointTransport.Rigidity.ambientSlice_cont
#check @Unified.JointTransport.Rigidity.push_limit
#print axioms Unified.JointTransport.Rigidity.push_limit
#check @Unified.JointTransport.Rigidity.representsProfile
#print axioms Unified.JointTransport.Rigidity.representsProfile
#check @Unified.JointTransport.Rigidity.representsProfile.unique
#print axioms Unified.JointTransport.Rigidity.representsProfile.unique
#check @Unified.JointTransport.Rigidity.transform_measure_eq
#print axioms Unified.JointTransport.Rigidity.transform_measure_eq
