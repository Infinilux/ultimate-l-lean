import ColumnFixedOD
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def factorId (M : Structure.{0}) : FullMap M M := ⟨id,fun _ _ h=>h,fun _ y=>⟨fun h=>⟨y,h,rfl⟩,fun ⟨_,h,eq⟩=>eq ▸ h⟩⟩

theorem fixed_degree_quotient {w D U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (space : M.IsFunctionSpace J X D V) (ne : ∃a,M.mem a V) :
    ∃ Q C T,PositiveFactorQuotient Z (factorId M) X U Q C T ∧ Wf_rel_d C T := by
  obtain ⟨v,vV⟩ := ne
  obtain ⟨f,ff,_⟩ := fn0_constant_l K (A:=D) vV
  obtain ⟨R,well,rel⟩ := wf_membership_l Z V
  obtain ⟨z,Q,C,T,rp⟩ := rp_model_exists_l J Z ultra.1.base_l
    (fun f fx=>fn0_of_function_l K ((space f).mp fx)) ⟨f,(space f).mpr (fn0_function_l K ff)⟩ R
  refine ⟨Q,C,T,⟨rp.map.projection,?_,?_,?_⟩,rp_wf_l Z hw dc ultra.1 cc (fun _ h=>h) well rp⟩
  · intro a ac
    obtain ⟨g,ga⟩ := (rp.map.range a).mp ac
    exact ⟨g,rp.map.projection.input_mem_of_pairMember ga,ga⟩
  · intro f g a b fa gb
    refine (rp_kernel_l J Z.1 ultra.1.base_l rp.map fa gb).trans ?_
    exact exists_congr fun p=>and_congr_right fun _=>forall_congr' fun x=>imp_congr_right fun _=>⟨
      fun ⟨y,yV,xy,xg⟩=>⟨y,xy,xg⟩,fun ⟨y,xy,xg⟩=>⟨y,((space f).mp (rp.map.projection.input_mem_of_pairMember fa)).output_mem_of_pairMember xy,xy,xg⟩⟩
  · intro f g a b fa gb
    refine (rp.relation f g a b fa gb).trans ?_
    exact exists_congr fun p=>and_congr_right fun _=>forall_congr' fun x=>imp_congr_right fun _=>⟨
      fun ⟨y,yV,z,zV,xy,xz,yz⟩=>⟨y,z,xy,xz,((rel y z).mp yz).2.2⟩,
      fun ⟨y,z,xy,xz,yz⟩=>⟨y,((space f).mp (rp.map.projection.input_mem_of_pairMember fa)).output_mem_of_pairMember xy,
        z,((space g).mp (rp.map.projection.input_mem_of_pairMember gb)).output_mem_of_pairMember xz,
        xy,xz,(rel y z).mpr ⟨((space f).mp (rp.map.projection.input_mem_of_pairMember fa)).output_mem_of_pairMember xy,
          ((space g).mp (rp.map.projection.input_mem_of_pairMember gb)).output_mem_of_pairMember xz,yz⟩⟩⟩

#print axioms fixed_degree_quotient
end UltimateL.RouteCol
