import Unified.DotTakeover.GroupBoxAll
import Unified.Theory06.VagueDensity
import DF5Restart

/-! Map the full local L¹ law into nonnegative profiles continuously.
No mass cutoff and no jointly measurable choice of state representatives. -/
open MeasureTheory Set Filter SheTheorem Unified TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Theory06.Vague (positiveL1loc)
open SHEClosed.Actual.BoxTight (LocalL1 Block Blocks measure interval TightAll)
open SHEClosed.Actual
set_option maxHeartbeats 750000


scoped instance blockSigma (n : ℕ) : MeasurableSpace (Block n) := borel _
scoped instance blockBorel (n : ℕ) : BorelSpace (Block n) := ⟨rfl⟩

abbrev NonnegativeProfile := {p : ∀ n, Block n // ∃ g : ℝ → ℝ, positiveL1loc g ∧
    ∀ n, ⇑(p n) =ᵐ[BoxTight.measure n] g}

def readPos (p : NonnegativeProfile) := p.property.choose

def nonnegative (z : LocalL1) : NonnegativeProfile := by
  refine ⟨fun n => Lp.posPart (z.val n),?_⟩
  obtain ⟨g,hg⟩ := z.property
  let f := fun x => max (g x) 0
  have h (n : ℕ) : ⇑(Lp.posPart (z.val n)) =ᵐ[BoxTight.measure n] f := by
    filter_upwards [Lp.coeFn_posPart (z.val n),hg n] with x hx hy
    rw [hx,hy]
  refine ⟨f,⟨locallyIntegrable_iff.mpr ?_,ae_of_all _ fun _ => le_max_right _ _⟩,h⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_ge R
  have hs : K ⊆ interval n := fun x hx => BoxTight.mem_interval.mpr
    (by simpa only [Real.norm_eq_abs] using (hR x hx).trans hn)
  exact ((memLp_one_iff_integrable.mp (Lp.memLp (Lp.posPart (z.val n)))).congr (h n)).mono_measure
    (Measure.restrict_mono hs le_rfl)

theorem nonnegative_cont : Continuous nonnegative := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  have hc : Continuous (fun z : LocalL1 => z.val n) :=
    (continuous_apply n).comp (show Continuous (fun z : LocalL1 => (z.val : Blocks)) from
      (show Topology.IsInducing (fun z : LocalL1 => (z.val : Blocks)) from ⟨rfl⟩).continuous)
  exact Lp.continuous_posPart.comp hc

theorem nonnegative_recover (z : LocalL1) (d : ℝ → ℝ≥0)
    (hd : ∀ n, ⇑(z.val n) =ᵐ[BoxTight.measure n] (fun y => (d y : ℝ))) :
    Unified.Theory06.Vague.density (readPos (nonnegative z)) = Paths.densityMeasure d := by
  have eq (n : ℕ) : ∀ᵐ y ∂volume, y ∈ interval n → readPos (nonnegative z) y = (d y : ℝ) := by
    apply (ae_restrict_iff' (show MeasurableSet (interval n) from measurableSet_Icc)).mp
    have hp : ⇑(Lp.posPart (z.val n)) =ᵐ[BoxTight.measure n] readPos (nonnegative z) :=
      (nonnegative z).property.choose_spec.2 n
    filter_upwards [hp,Lp.coeFn_posPart (z.val n),hd n] with x hx hy he
    rw [← hx,hy,he,max_eq_left (NNReal.coe_nonneg _)]
  apply withDensity_congr_ae
  filter_upwards [ae_all_iff.mpr eq] with y hy
  obtain ⟨n,hn⟩ := exists_nat_ge |y|
  rw [hy n (BoxTight.mem_interval.mpr hn),ENNReal.ofReal_coe_nnreal]

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.readPos
#print axioms CriticalGeometry.DF5.readPos
#check @CriticalGeometry.DF5.nonnegative
#print axioms CriticalGeometry.DF5.nonnegative
#check @CriticalGeometry.DF5.nonnegative_cont
#print axioms CriticalGeometry.DF5.nonnegative_cont
#check @CriticalGeometry.DF5.nonnegative_recover
#print axioms CriticalGeometry.DF5.nonnegative_recover
