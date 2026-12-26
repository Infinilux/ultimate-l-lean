import ColumnZhuCheckedTraceParams
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 4500000

noncomputable def ZhuCheckedTraceParams.stableDeck {w U z:M.Domain}{d:ZhuCheckedCertDeck Z w U z}
    (a:ZhuCheckedTraceParams Z d)(P L b p τ x f g:M.Domain)(ord:Cond_order_d M P L P)
    (bp:M.mem b P)(pp:M.mem p P)(top:∀q,M.mem q P→Rd_entry_d q b L)(nt:Name_d M P τ):ZhuStableDeck M:=
  ⟨P,L,b,p,τ,a.packet,a.R,x,f,g,ord,bp,pp,top,nt⟩

noncomputable def zhu_checked_trace_generic {w U z:M.Domain}{d:ZhuCheckedCertDeck Z w U z}
    (a:ZhuCheckedTraceParams Z d)(P L b p τ x f g:M.Domain)(ord:Cond_order_d M P L P)
    (bp:M.mem b P)(pp:M.mem p P)(top:∀q,M.mem q P→Rd_entry_d q b L)(nt:Name_d M P τ)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀c,Gval_d M P L P G c (e.map c))
    (u:(extension_l M Z P L P G).Domain)(uv:Qval_d M P L P G τ u)
    (rr:(extension_l M Z P L P G).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l ord Z gen))) u (e.map w) (e.map w)):
    ZhuTraceGenericDeck Z (a.stableDeck Z P L b p τ x f g ord bp pp top nt) G:=
  ⟨gen,e,ground,d.image Z (preserves_zf_l ord Z gen) e rr,
    a.genericImage Z (preserves_zf_l ord Z gen) e rr,
    zhu_checked_trace_packet_image Z (preserves_zf_l ord Z gen) a e rr,rfl,uv⟩

include Z in
theorem zhu_actual_checked_map {P L:M.Domain}(ord:Cond_order_d M P L P){G:M.Domain→Prop}
    (gen:Generic_d M P L P G):
    ∃e:FullMap M (extension_l M Z P L P G),
      (∀x,Gval_d M P L P G x (e.map x))∧
      ∀x,(extension_l M Z P L P G).IsOrdinal x→∃a,M.IsOrdinal a∧e.map a=x:=by
  obtain ⟨p,pg⟩:=gen.inhabited
  obtain ⟨f,fc,ff,fi,ordmap⟩:=check_map_ordinals_l ord Z gen pg
  let e:FullMap M (extension_l M Z P L P G):=⟨f,fi,ff⟩
  exact ⟨e,fun a=>(gval_check_map_l ord Z gen pg f fc a (f a)).mpr rfl,fun x ox=>(ordmap x).mp ox⟩

#print axioms zhu_checked_trace_generic
#print axioms zhu_actual_checked_map
end UltimateL.RouteCol
