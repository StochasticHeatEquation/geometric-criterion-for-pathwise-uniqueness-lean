import Unified.Local16.StrongOriginalActual
import Unified.Local16.StrongSection

/- The Bool family gives two arbitrary starts on one actual driver.
No order between them is needed in the estimate. This construction of
the Borel solution kernel uses no limit theorem with varying starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance SolutionsActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open ClockRoot SheTheorem
open G23.JointLaw (Joint law IsKernel WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {γ : ℝ}

theorem white_graph_family (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    ∃ Q : State → ProbabilityMeasure (Joint WhiteData),
      (∀ μ, WhiteLaw.{0} b.regular γ μ (Q μ)) ∧
      (∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = Q μ) ∧
      (∀ μ, ∃ g : WhiteData → Cad, Measurable g ∧
        ∀ᵐ z ∂(Q μ : Measure (Joint WhiteData)), g z.2 = z.1) ∧
      IsKernel Q := by
  have source (μ : State) : ∃ Q, WhiteLaw.{0} b.regular γ μ Q ∧
      (∀ R, WhiteLaw.{0} b.regular γ μ R → R = Q) ∧
      ∃ g : WhiteData → Cad, Measurable g ∧
        ∀ᵐ z ∂(Q : Measure (Joint WhiteData)), g z.2 = z.1 := by
    obtain ⟨S,hc,W,X,u,x⟩ := white_source b h μ
    obtain ⟨p,hp⟩ := white_core (b:=b) hc x
    obtain ⟨g,hg⟩ := white_full W hp
    refine ⟨law S.P μ X (whiteRecord W),⟨h,S,W,X,u,⟨x.data,x.equation⟩,rfl⟩,
      white_law_unique (b:=b) hc x,law_ae x.data (white_meas W)
        hg.measurable hg.cadlag hg.agrees⟩
  choose Q hw hu hq using source
  refine ⟨Q,hw,hu,hq,?_⟩
  choose q mq hq' using hq
  have hm := noise_fixed hu (white_pairs b h)
  refine kernel_from_estimates b γ (by norm_num) le_rfl hm mq hq' ?_
  intro μ ν
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨S,_,W,X,u,hx,_⟩ := white_common M b h
  have hs (i : Bool) := discern hu hm mq hq' (hx i).data (white_meas W)
    (white_swapped (b:=b) (hx i))
  exact joint_estimates (b:=b) (d:=.white W) (μ:=μ) (ν:=ν)
    (hx false) (hx true) (hs false).1 mq (hs false).2 (hs true).2

theorem white_measurable_family (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f := by
  obtain ⟨Q,hq,hu,hg,hk⟩ := white_graph_family b h
  obtain ⟨K,hK,f,hf⟩ := assemble hq hu hg hk (white_pairs b h)
  exact ⟨(Q 0 : Measure (Joint WhiteData)).snd,inferInstance,K,hK,f,hf⟩

theorem marked_graph_family (δ : Stable.Index) (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ Q : State → ProbabilityMeasure (Joint MarkedData),
      (∀ μ, MarkedLaw.{0} (α:=δ) b.regular γ μ (Q μ)) ∧
      (∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q μ) ∧
      (∀ μ, ∃ g : MarkedData → Cad, Measurable g ∧
        ∀ᵐ z ∂(Q μ : Measure (Joint MarkedData)), g z.2 = z.1) ∧
      IsKernel Q := by
  have source (μ : State) : ∃ Q, MarkedLaw.{0} (α:=δ) b.regular γ μ Q ∧
      (∀ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q) ∧
      ∃ g : MarkedData → Cad, Measurable g ∧
        ∀ᵐ z ∂(Q : Measure (Joint MarkedData)), g z.2 = z.1 := by
    obtain ⟨S,hc,D,X,u,x⟩ := marked_source δ b h μ
    obtain ⟨p,hp⟩ := marked_core (b:=b) hc x
    obtain ⟨g,hg⟩ := marked_full hp
    refine ⟨law S.P μ X (fullArray D .all),⟨h,S,D,X,u,⟨x.data,x.equation⟩,rfl⟩,
      marked_law_unique (b:=b) hc x,law_ae x.data (fullArray_meas_filtered D .all)
        hg.measurable hg.cadlag hg.agrees⟩
  choose Q hw hu hq using source
  refine ⟨Q,hw,hu,hq,?_⟩
  choose q mq hq' using hq
  have hm := noise_fixed hu (marked_pairs (δ:=δ) b h)
  refine kernel_from_estimates b γ (zero_lt_one.trans δ.property.1) δ.property.2.le hm mq hq' ?_
  intro μ ν
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨S,_,D,X,u,hx,_⟩ := marked_common M δ b h
  have hs (i : Bool) := discern hu hm mq hq' (hx i).data (fullArray_meas_filtered D .all)
    (marked_swapped (b:=b) (hx i))
  exact joint_estimates (b:=b) (d:=.marked D) (μ:=μ) (ν:=ν)
    (hx false) (hx true) (hs false).1 mq (hs false).2 (hs true).2

theorem marked_measurable_family (δ : Stable.Index) (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f := by
  obtain ⟨Q,hq,hu,hg,hk⟩ := marked_graph_family δ b h
  obtain ⟨K,hK,f,hf⟩ := assemble hq hu hg hk (marked_pairs (δ:=δ) b h)
  exact ⟨(Q 0 : Measure (Joint MarkedData)).snd,inferInstance,K,hK,f,hf⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_graph_family
#print axioms Unified.Local16.Strong.white_graph_family
#check @Unified.Local16.Strong.white_measurable_family
#print axioms Unified.Local16.Strong.white_measurable_family
#check @Unified.Local16.Strong.marked_graph_family
#print axioms Unified.Local16.Strong.marked_graph_family
#check @Unified.Local16.Strong.marked_measurable_family
#print axioms Unified.Local16.Strong.marked_measurable_family
