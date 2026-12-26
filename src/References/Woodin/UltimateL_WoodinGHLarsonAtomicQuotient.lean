import UltimateL_WoodinGHLarsonVariableAddresses
import UltimateL_WoodinGHDiagonalReply

/-! The actual binary chart of the bounded address quotient. Labels
include the unary atoms on the diagonal and the binary atoms for the
poset and its dense rows. No elementarity or unbounded witness choice
is needed to build or read this chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhVarAtomAt / ghVarAtomAt_m (L k f g d) in M :=
  ⟪∃ x y, rd_entry0_sat_l(d,x,f) ∧ rd_entry0_sat_l(d,y,g) ∧ GhSliceLocalRel(L,d,k,x,y)⟫

set_predicate GhVarAtomLarge / ghVarAtomLarge_m (U L k f g) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, GhVarAtomAt(L,k,f,g,d)⟫

set_predicate GhVarGlobalAtom / ghVarGlobalAtom_m (U L q k a b) in M :=
  ⟪∃ f g, rd_entry0_sat_l(f,a,q) ∧ rd_entry0_sat_l(g,b,q) ∧ GhVarAtomLarge(U,L,k,f,g)⟫

private set_predicate GhVarAtomRow / ghVarAtomRow_m (U L q X k R) in M :=
  ⟪(∀ p ∈ R, ∃ a b, kpair0_sat_l(p,a,b)) ∧
    ∀ a b, rd_entry0_sat_l(a,b,R) ↔ a ∈ X ∧ b ∈ X ∧ GhVarGlobalAtom(U,L,q,k,a,b)⟫

include Z in
private theorem s_var_atom_transport {D U κ L k f g f' g' : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (ff : Fn0_d D κ f) (gf : Fn0_d D κ g)
    (ef : Rp_eq_d κ U f f') (eg : Rp_eq_d κ U g g')
    (h : GhVarAtomLarge (M:=M) U L k f g) :
    GhVarAtomLarge (M:=M) U L k f' g' := by
  obtain ⟨A,au,fa⟩ := ef
  obtain ⟨B,bu,gb⟩ := eg
  obtain ⟨C,cu,hit⟩ := h
  obtain ⟨P,pu,pa,pb⟩ := base.meet A B au bu
  obtain ⟨S,su,sp,sc⟩ := base.meet P C pu cu
  refine ⟨S,su,fun d sd => ?_⟩
  obtain ⟨a,_,da,da'⟩ := fa d (pa d (sp d sd))
  obtain ⟨b,_,db,db'⟩ := gb d (pb d (sp d sd))
  obtain ⟨x,y,dx,dy,loc⟩ := hit d (sc d sd)
  obtain rfl := (fn0_function_l K ff).1.2 d x a dx da
  obtain rfl := (fn0_function_l K gf).1.2 d y b dy db
  exact ⟨x,y,da',db',loc⟩

include Z in
theorem gh_var_atom_well_defined {D U κ L k f g f' g' : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (ff : Fn0_d D κ f) (gf : Fn0_d D κ g)
    (ff' : Fn0_d D κ f') (gf' : Fn0_d D κ g')
    (ef : Rp_eq_d κ U f f') (eg : Rp_eq_d κ U g g') :
    GhVarAtomLarge (M:=M) U L k f g ↔ GhVarAtomLarge (M:=M) U L k f' g' :=
  ⟨s_var_atom_transport Z base ff gf ef eg,
    s_var_atom_transport Z base ff' gf' ef.symm_l eg.symm_l⟩

theorem gh_var_global_atom_iff {D U κ L k H δ q a b f g : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (qdata : GhVarOrdinalAddress Z D U κ H δ q)
    (reps : ∀ h, M.mem h H → Fn0_d D κ h)
    (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b q) :
    GhVarGlobalAtom (M:=M) U L q k a b ↔ GhVarAtomLarge (M:=M) U L k f g := by
  constructor
  · rintro ⟨f',g',f'a,g'b,hit⟩
    exact s_var_atom_transport Z base (reps f' (qdata.function.input_mem_of_pairMember f'a))
      (reps g' (qdata.function.input_mem_of_pairMember g'b))
      ((qdata.read f' f a a f'a fa).1.mp rfl) ((qdata.read g' g b b g'b gb).1.mp rfl) hit
  · exact fun h => ⟨f,g,fa,gb,h⟩

include Z in
private theorem s_var_atom_row_exists (U L q X k : M.Domain) :
    ∃ R, GhVarAtomRow (M:=M) U L q X k R := by
  obtainₛ R,rel,read := ⟪a,b ∈ X | GhVarGlobalAtom(U,L,q,k,a,b)⟫ using J
  exact ⟨R,rel.1,read⟩

/-- Separate the actual relation for each label and collect the
unique rows into one graph. The displayed reading law is valid for
*every* pair of representatives of the two quotient addresses. -/
theorem gh_var_atomic_chart {D U κ L H δ q : M.Domain} (I : M.Domain)
    (base : FilterZF.Base_d (ℳ:=M) D U) (qdata : GhVarOrdinalAddress Z D U κ H δ q)
    (reps : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ W G, Fn0_d I W G ∧
      (∀ k R, Rd_entry_d k R G → M.IsSetRelationOn J R δ) ∧
      ∀ k, M.mem k I → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
        (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g) := by
  obtainₛ X,prod := ⟪δ × δ⟫ using J
  obtainₛ W,pow := ⟪𝒫(X)⟫
  obtainₛ (point) G,gf,read := ⟪k ∈ I ↦ R ∈ W | GhVarAtomRow(U,L,q,δ,k,R)⟫ using J
  case value =>
    intro k _
    obtain ⟨R,rr⟩ := s_var_atom_row_exists Z U L q δ k
    have rw : M.mem R W := (pow R).mpr (by
      intro p pr
      obtain ⟨a,b,hab⟩ := rr.1 p pr
      obtain ⟨ad,bd,_⟩ := (rr.2 a b).mp ⟨p,hab,pr⟩
      exact (prod p).mpr ⟨a,ad,b,bd,hab⟩)
    refine ⟨R,rw,rr,fun S ss => ?_⟩
    exact (show M.IsSetRelation J R from rr.1).eq_of_pairMember_iff Z.1 ss.1
      (fun a b => (rr.2 a b).trans (ss.2 a b).symm)
  refine ⟨W,G,fn0_of_function_l K gf,?_,?_⟩
  · intro k R kr
    have rr := ((read k R).mp kr).2
    exact ⟨rr.1,fun a b ab => let h := (rr.2 a b).mp ab; ⟨h.1,h.2.1⟩⟩
  · intro k ki f g a b fa gb
    have adj := gh_var_global_atom_iff Z base qdata reps (k:=k) (L:=L) fa gb
    constructor
    · rintro ⟨R,kr,ab⟩
      exact adj.mp (((((read k R).mp kr).2.2 a b).mp ab).2.2)
    · intro h
      obtain ⟨R,_,kr⟩ := gf.2.2 k ki
      exact ⟨R,kr,(((read k R).mp kr).2.2 a b).mpr
        ⟨qdata.function.output_mem_of_pairMember fa,qdata.function.output_mem_of_pairMember gb,adj.mpr h⟩⟩

#print axioms gh_var_atom_well_defined
#print axioms gh_var_global_atom_iff
#print axioms gh_var_atomic_chart
end UltimateL.Intro.RankMarker
