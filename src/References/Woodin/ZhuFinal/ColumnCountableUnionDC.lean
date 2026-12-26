import ColumnVpClosedPlay
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate EnumRow / enumRow_m (w G i e) in M using J,Z.1 :=
  ⟪∃ A,rd_entry0_sat_l(i,A,G) ∧ Fn0_d(w,A,e) ∧
      ∀ a ∈ A,∃ n ∈ w,rd_entry0_sat_l(n,a,e)⟫
set_predicate EnumUnionDigit / enumUnionDigit_m (w N E k a) in M using J :=
  ⟪∃ i ∈ w,∃ j ∈ w,Np_d(N,i,j,k) ∧ ∃ e,rd_entry0_sat_l(i,e,E) ∧ rd_entry0_sat_l(j,a,e)⟫

include Z in
theorem countable_union_dc_enum {w Q A G : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (gf : M.IsSetFunctionFromTo J G w A)
    (row : ∀ i a,Rd_entry_d i a G → M.MemberSubset a Q ∧ ∃ e,M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a) :
    ∃ D f,M.IsSetFunctionFromTo J f w D ∧ M.IsSetSurjectiveOnto J f w D ∧
      ∀ x,M.mem x D ↔ ∃ i a,Rd_entry_d i a G ∧ M.mem x a := by
  obtain ⟨U,ur⟩ := ZF.exists_functionSpace Z J w Q
  let φ : BinarySchema 2 := ⟨closedₛ enumRow_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := (⟨fun _=>w,fun _=>w⟩ : Env M 1).push G
  have sat i e : φ.denote ρ i e ↔ EnumRow w G i e := by
    exact enumRow_sat_l Z ((ρ.push i).push e) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨E,ef,es⟩ := dc_uniformize_formula_l Z φ ρ hw dc (X:=U) (fun i iw=>by
    obtain ⟨a,aa,ia⟩ := gf.2.2 i iw
    obtain ⟨sub,e,ef,eo⟩ := row i a ia
    have fn : M.IsSetFunctionFromTo J e w Q := ⟨ef.1,ef.2.1,fun n nw=>by
      obtain ⟨x,xa,nx⟩ := ef.2.2 n nw; exact ⟨x,sub x xa,nx⟩⟩
    exact ⟨e,(ur e).mpr fn,(sat i e).mpr ⟨a,ia,fn0_of_function_l K ef,eo⟩⟩)
  obtainₛ D,dr := ⟪x ∈ Q | ∃ i a,rd_entry0_sat_l(i,a,G) ∧ x ∈ a⟫
  have dr' x : M.mem x D ↔ ∃ i a,Rd_entry_d i a G ∧ M.mem x a := by
    exact ⟨fun h=>((dr x).mp h).2,fun ⟨i,a,ia,xa⟩=>(dr x).mpr ⟨(row i a ia).1 x xa,i,a,ia,xa⟩⟩
  obtain ⟨N,np⟩ := npair_exists_l J Z hw
  have er i e (ie : Rd_entry_d i e E) := (sat i e).mp (es i e ie)
  obtainₛ (point) f,ff,fr := ⟪k ∈ w ↦ x ∈ D | x ∈ D ∧ EnumUnionDigit(w,N,E,k,x)⟫ using J
  case total =>
    intro k kw
    obtain ⟨i,j,iw,jw,n⟩ := np_surj_l J np kw
    obtain ⟨e,eU,ie⟩ := ef.2.1 i iw
    obtain ⟨a,ia,fn,onto⟩ := er i e ie
    obtain ⟨x,xa,jx⟩ := fn.2.1 j jw
    exact ⟨x,(dr' x).mpr ⟨i,a,ia,xa⟩,i,iw,j,jw,n,e,ie,jx⟩
  case unique =>
    intro k kw x y ⟨xd,i,iw,j,jw,n,e,ie,jx⟩ ⟨yd,i',i'w,j',j'w,t,e',ie',jy⟩
    obtain ⟨rfl,rfl⟩ := np_injective_l J np n t
    have eq := (fn0_function_l K ef).1.2 _ _ _ ie ie'
    subst e'
    obtain ⟨a,ia,fn,onto⟩ := er i e ie
    exact (fn0_function_l K fn).1.2 _ _ _ jx jy
  refine ⟨D,f,ff,?_,dr'⟩
  intro x xd
  obtain ⟨i,a,ia,xa⟩ := (dr' x).mp xd
  have iw := gf.input_mem_of_pairMember ia
  obtain ⟨e,eU,ie⟩ := ef.2.1 i iw
  obtain ⟨b,ib,fn,onto⟩ := er i e ie
  have eq := gf.1.2 _ _ _ ib ia
  subst b
  obtain ⟨j,jw,jx⟩ := onto x xa
  obtain ⟨k,kw,n⟩ := np_total_l J np iw jw
  exact ⟨k,kw,(fr k x).mpr ⟨kw,xd,i,iw,j,jw,n,e,ie,jx⟩⟩
#print axioms countable_union_dc_enum
end UltimateL.RouteCol
