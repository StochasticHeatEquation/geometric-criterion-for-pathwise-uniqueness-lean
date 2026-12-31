import DriverSquare

/- Read a hit in an open interval from the recovered continuous density.
Compact subintervals detect zeros even if no rational point is a zero. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
local notation "Profile" => C(ℝ,ℝ≥0)

theorem intervalCrossing {S : Set ℝ} (cs : IsClosed S) {a b : ℝ} :
    (frontier S ∩ Ioo a b).Nonempty ↔
    (∃ x ∈ Ioo a b, x ∈ S) ∧ (∃ y ∈ Ioo a b, y ∉ S) := by
  constructor
  · rintro ⟨x,hx,ix⟩
    rw [cs.frontier_eq] at hx
    refine ⟨⟨x,ix,hx.1⟩,?_⟩
    by_contra! h
    exact hx.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_Ioo.mem_nhds ix) (fun y hy => h y hy)))
  rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  by_contra h
  have ins (z) (hz : z ∈ Ioo a b) (ez : z ∈ S) : z ∈ interior S := by
    by_contra q
    exact h ⟨z,cs.frontier_eq.symm ▸ (show z ∈ S \ interior S from ⟨ez,q⟩),hz⟩
  have cover : Ioo a b ⊆ interior S ∪ Sᶜ := by
    intro z hz
    by_cases ez : z ∈ S
    · exact .inl (ins z hz ez)
    exact .inr ez
  obtain ⟨z,_,i,c⟩ := isPreconnected_Ioo (interior S) (Sᶜ) isOpen_interior cs.isOpen_compl
    cover ⟨x,hx,ins x hx ex⟩ ⟨y,hy,ey⟩
  exact c (interior_subset i)

theorem compactZero (a b : ℝ) :
    IsClosed {f : Profile | ∃ x ∈ Icc a b, f x = 0} := by
  let S := {p : Profile × Icc a b | p.1 p.2.val = 0}
  have c : IsClosed S := isClosed_eq
    (continuous_eval.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    continuous_const
  have e : {f : Profile | ∃ x ∈ Icc a b, f x = 0} = Prod.fst '' S := by
    ext f
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(f,⟨x,hx⟩),h,rfl⟩
    rintro ⟨⟨g,x⟩,hg,rfl⟩
    exact ⟨x.val,x.property,hg⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace S c

theorem profileDetector (a b : ℝ) :
    MeasurableSet {f : Profile | (frontier {x | (f x:ℝ) = 0} ∩ Ioo a b).Nonempty} := by
  let U := {f : Profile | ∃ x ∈ Ioo a b, f x = 0}
  let V := {f : Profile | ∃ y ∈ Ioo a b, f y ≠ 0}
  have mu : MeasurableSet U := by
    have e : U = ⋃ p : ℚ × ℚ, ⋃ (_ : Icc (p.1:ℝ) p.2 ⊆ Ioo a b),
        {f : Profile | ∃ x ∈ Icc (p.1:ℝ) p.2, f x = 0} := by
      ext f
      simp only [mem_iUnion,mem_ofPred_eq]
      constructor
      · rintro ⟨x,⟨ax,xb⟩,fx⟩
        obtain ⟨u,au,ux⟩ := exists_rat_btwn ax
        obtain ⟨v,xv,vb⟩ := exists_rat_btwn xb
        exact ⟨(u,v),fun _ hy => ⟨au.trans_le hy.1,hy.2.trans_lt vb⟩,x,⟨ux.le,xv.le⟩,fx⟩
      rintro ⟨p,h,x,hx,fx⟩
      exact ⟨x,h hx,fx⟩
    rw [e]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      (compactZero _ _).measurableSet
  have mv : IsOpen V := by
    have e : V = ⋃ x ∈ Ioo a b, {f : Profile | f x ≠ 0} := by ext; simp [V]
    rw [e]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ =>
      (isClosed_eq (show Continuous (fun g : Profile => g x) from continuous_eval.comp (continuous_id.prodMk (continuous_const (y:=x)))) continuous_const).isOpen_compl
  have e : {f : Profile | (frontier {x | (f x:ℝ) = 0} ∩ Ioo a b).Nonempty} = U ∩ V := by
    ext f
    simp only [mem_ofPred_eq,NNReal.coe_eq_zero]
    exact intervalCrossing (isClosed_eq f.continuous continuous_const)
  rw [e]
  exact mu.inter mv.measurableSet

noncomputable def detects (x r : ℝ) : Set FM :=
  {ν | (frontier {y | (Shift.recoveredProfile ν y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty}

theorem detectsMeas (x r : ℝ) : MeasurableSet (detects x r) :=
  Shift.measurable_recover (profileDetector _ _)

theorem detectsSpec {ν : FM} {f : ℝ → ℝ≥0} (cf : Continuous f)
    (e : (ν : Measure ℝ) = Paths.densityMeasure f) (x r : ℝ) :
    ν ∈ detects x r ↔ (frontier {y | (f y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty := by
  have eq := Paths.density_unique (Shift.recoveredProfile ν).continuous cf
    ((Shift.recover_spec (μ:=ν) ⟨f,cf,e⟩).symm.trans e)
  unfold detects
  simp only [mem_ofPred_eq,eq]

end CriticalGeometry
